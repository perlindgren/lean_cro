import LeanCro.Execution

open Lean Elab Command

namespace CRO

/-- Signature marker for an operation that returns a result synchronously. -/
inductive Request (α : Type u) : Type u

/-- Signature marker for an asynchronous operation. -/
inductive Action : Type

declare_syntax_cat croBinder
syntax ppHardSpace "(" ident " : " term ")" : croBinder

declare_syntax_cat croMember
syntax ident croBinder* " : " term " := " term : croMember
syntax ident " := " ident many(colGt ident) : croMember

declare_syntax_cat croInput
syntax "input " ident " := " ident : croInput

syntax (name := croReactive) "reactive " ident croBinder* " : " ident
  " where " many1Indent(ppLine croMember) : command
syntax (name := croSystem) "system " ident croBinder* " where"
  ppLine "root " " := " ident many(colGt ident) (ppLine croInput)* : command

syntax (name := croSync) "sync " term : term
syntax (name := croAsync) "async " term : term
syntax (name := croAfter) "after " term:max ppHardSpace term : term
syntax (name := croBefore) "after " term:max " before " term:max ppHardSpace term : term

declare_syntax_cat croCapture
syntax ppHardSpace "(" ident " : " term " := " term ")" : croCapture
syntax (name := croInlineAsync) (priority := high)
  ppAllowUngrouped "async " &"Action " croCapture* " do " doSeq : term
syntax (name := croInlineAfter) (priority := high)
  ppAllowUngrouped "after " term:max ppHardSpace &"Action " croCapture* " do " doSeq : term
syntax (name := croInlineBefore) (priority := high)
  ppAllowUngrouped "after " term:max " before " term:max ppHardSpace &"Action "
  croCapture* " do " doSeq : term

syntax (name := croActionDeadline)
  ppAllowUngrouped "before " term:max " do " doSeq : term

private abbrev Binder := Ident × Term

private structure Signature where
  name : Ident
  arguments : Array Term := #[]
  result : Term
  kind : CallKind
  deriving Inhabited

private structure Field where
  name : Ident
  type : Term
  initial : Term
  deriving Inhabited

private structure Handler where
  name : Ident
  binders : Array Binder
  result : Term
  body : Term
  deadline : Option Term := none
  deriving Inhabited

private structure InstanceDecl where
  name : Ident
  implementation : Ident
  arguments : Array Ident
  deriving Inhabited

private structure Template where
  parameters : Array Binder
  references : NameMap Name
  interfaceName : Name
  operations : Array Signature
  fields : Array Field
  handlers : Array Handler
  children : Array InstanceDecl
  deriving Inhabited

-- Keep resolved interfaces and source bodies across imports. Systems elaborate the
-- bodies once their concrete object identities are known.
private initialize templates : SimplePersistentEnvExtension (Name × Template) (NameMap Template) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (name, declaration) => state.insert name declaration
    addImportedFn := fun entries =>
      entries.foldl (fun state entries => entries.foldl
        (fun state (name, declaration) => state.insert name declaration) state) {}
  }

-- Lean's standard hover and definition requests can use these private anchors
-- before a reactive template has been instantiated by any system.
private initialize editorAnchors : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (key, name) => state.insert key name
    addImportedFn := fun entries =>
      entries.foldl (fun state entries => entries.foldl
        (fun state (key, name) => state.insert key name) state) {}
  }

private def templateKey (name : Name) : Name := .str `templates name.toString

private def addEditorAnchor (key : Name) (token : Ident) (documentation : String) : CommandElabM Unit := do
  let name := mkPrivateName (← getEnv) (`CRO.Editor ++ key)
  liftTermElabM <| Lean.addDecl (.defnDecl {
    name, levelParams := [], type := mkConst ``Unit, value := mkConst ``Unit.unit
    hints := .abbrev, safety := .safe
  })
  addDeclarationRangesFromSyntax name token.raw
  addDocStringCore name documentation
  modifyEnv (editorAnchors.addEntry · (key, name))

private def addEditorInfo (stx : Syntax) (key : Name) : CommandElabM Unit := do
  if let some name := (editorAnchors.getState (← getEnv)).find? key then
    pushInfoLeaf (.ofDocElabInfo { elaborator := .anonymous, stx, name, kind := .command })

private def addFieldInfo (stx : Syntax) (interfaceName field : Name) : CommandElabM Unit := do
  let env ← getEnv
  if let some owner := findField? env interfaceName field then
    if let some projection := getProjFnForField? env owner field then
      liftCoreM <| addConstInfo stx projection

private def operationDoc (owner : Name) (signature : Signature) : CoreM String := do
  let arguments ← signature.arguments.toList.mapM fun term =>
    return (← Lean.PrettyPrinter.ppTerm term).pretty
  let result ← if signature.kind == .sync then
    (fun formatted => "Request " ++ formatted.pretty) <$> Lean.PrettyPrinter.ppTerm signature.result
  else pure "Action"
  let kind := if signature.kind == .sync then "Synchronous request" else "Asynchronous action"
  let type := String.intercalate " → " (arguments ++ [result])
  return s!"{kind} on `{owner}`.\n\n```lean\n{signature.name.getId} : {type}\n```"

private partial def lookup (entries : NameMap α) (scope name : Name) : Option (Name × α) :=
  match entries.find? (scope ++ name) with
  | some value => some (scope ++ name, value)
  | none => if scope.isAnonymous then none else lookup entries scope.getPrefix name

private def parseBinder (binder : TSyntax `croBinder) : CommandElabM Binder := do
  let `(croBinder| ($name : $type)) := binder
    | throwErrorAt binder "expected a typed parameter"
  return (name, type)

private def referenceInterface (type : Term) : Option Ident := do
  guard (type.raw.getKind == ``Lean.Parser.Term.app && type.raw[0].isIdent &&
    type.raw[0].getId == `Ref && type.raw[1].getArgs.size == 1 && type.raw[1][0].isIdent)
  return ⟨type.raw[1][0]⟩

private def distinct (names : Array Ident) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  for name in names do
    if seen.contains name.getId then
      throwErrorAt name "duplicate name '{name.getId}'"
    seen := seen.insert name.getId

private def operationType (type : Term) : Option (CallKind × Term) :=
  if type.raw.isIdent && (type.raw.getId == `Action || type.raw.getId == ``Action) then
    some (.async, ⟨(mkIdent ``Unit).raw⟩)
  else if type.raw.getKind == ``Lean.Parser.Term.app && type.raw[0].isIdent &&
      (type.raw[0].getId == `Request || type.raw[0].getId == ``Request) &&
      type.raw[1].getArgs.size == 1 then
    some (.sync, ⟨type.raw[1][0]⟩)
  else none

private def resolveInterface (id : Ident) : CommandElabM Name := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id.raw
  unless isStructure (← getEnv) name do
    throwErrorAt id "expected a structure interface"
  unless (← getConstInfo name).type.isSort do
    throwErrorAt id "interface '{name}' must be a structure without parameters"
  return name

private def signatureTerm (type : Expr) : MetaM Term :=
  withOptions (fun opts => opts.setBool `pp.fullNames true |>.setBool `pp.notation false)
    (Lean.PrettyPrinter.delab type)

private def readInterface (name : Name) : CommandElabM (Array Signature) := liftTermElabM do
  let info ← getConstInfo name
  let fields := (getStructureFieldsFlattened (← getEnv) name false).toList.eraseDups.toArray
  Meta.withLocalDeclD `self (mkConst name (info.levelParams.map Level.param)) fun self =>
    fields.mapM fun field => do
      let projection ← Meta.mkProjection self field
      let type ← Meta.inferType projection
      Meta.forallTelescopeReducing type fun args result => do
        let arguments ← args.mapM fun arg => do
          let decl ← arg.fvarId!.getDecl
          unless decl.binderInfo.isExplicit && !decl.type.hasFVar do
            throwError "operation '{field}' requires explicit, nondependent arguments"
          signatureTerm decl.type
        let name := mkIdent field
        if result.isConstOf ``Action then
          return { name, arguments, result := ⟨(mkIdent ``Unit).raw⟩, kind := .async }
        if result.isAppOfArity ``Request 1 && !result.hasFVar then
          return { name, arguments, result := ← signatureTerm result.appArg!, kind := .sync }
        throwError "interface field '{field}' must be a Request or an Action"

private def parseTemplate (declaration : Syntax) : CommandElabM Template := do
  let `(command| reactive $_:ident $params:croBinder* : $iface:ident
      where $members:croMember*) := declaration
    | throwErrorAt declaration "expected a reactive definition"
  let interfaceName ← resolveInterface iface
  let operations ← withRef iface <| readInterface interfaceName
  let parameters ← params.mapM parseBinder
  let mut references : NameMap Name := {}
  for (parameter, type) in parameters do
    if let some ref := referenceInterface type then
      references := references.insert parameter.getId (← resolveInterface ref)
  let mut fields := #[]
  let mut handlers := #[]
  let mut children := #[]
  for member in members do
    match member with
    | `(croMember| $name:ident := $implementation:ident $arguments:ident*) =>
      children := children.push { name, implementation, arguments }
    | `(croMember| $name:ident $args:croBinder* : $type:term := $body:term) =>
      if let some (kind, result) := operationType type then
        let some entry := operations.find? (fun entry => entry.name.getId == name.getId)
          | throwErrorAt name "operation '{name.getId}' is absent from interface '{interfaceName}'"
        if entry.kind != kind || entry.arguments.size != args.size then
          throwErrorAt name "operation '{name.getId}' has a different kind or arity from its interface"
        let binders ← args.mapM parseBinder
        distinct (binders.map Prod.fst)
        let (body, deadline) ← match body with
          | `(term| before $deadline:term do $body:doSeq) => do
            unless kind == .async do
              throwErrorAt name "only an Action may declare a deadline"
            pure (← `(do $body:doSeq), some deadline)
          | _ => pure (body, none)
        handlers := handlers.push { name, binders, result, body, deadline }
      else
        if body.raw.getKind == ``croActionDeadline then
          throwErrorAt name "only an Action may declare a deadline"
        unless args.isEmpty do
          throwErrorAt name "state fields do not take parameters"
        fields := fields.push { name, type, initial := body }
    | _ => throwErrorAt member "expected a state field, handler, or static child"
  distinct (parameters.map Prod.fst ++ fields.map Field.name ++ handlers.map Handler.name ++
    children.map InstanceDecl.name ++ #[mkIdent `self])
  for entry in operations do
    unless handlers.any (fun handler => handler.name.getId == entry.name.getId) do
      throwErrorAt iface "implementation is missing operation '{entry.name.getId}'"
  for handler in handlers do
    distinct (parameters.map Prod.fst ++ fields.map Field.name ++ handler.binders.map Prod.fst)
  return { parameters, references, interfaceName, operations, fields, handlers, children }

private def callTarget (call : Syntax) : Syntax :=
  if call.getKind == ``Lean.Parser.Term.app then call[0] else call

private def implicitRequest (template : Template) (stx : Syntax) : Bool :=
  if stx.getKind != ``Lean.Parser.Term.doExpr then false
  else
    match (callTarget stx[0]).getId with
    | .str .anonymous method =>
      template.operations.any (fun operation => operation.name.getId == Name.mkSimple method)
    | .str (.str .anonymous receiver) _ =>
      let receiver := Name.mkSimple receiver
      receiver == `self || template.references.contains receiver ||
        template.children.any (fun child => child.name.getId == receiver)
    | _ => false

private partial def addHandlerInfo (owner scope : Name) (template : Template) (stx : Syntax) :
    CommandElabM Unit := do
  let target :=
    if stx.getKind == ``croSync || stx.getKind == ``croAsync then some (callTarget stx[1])
    else if stx.getKind == ``croAfter then some (callTarget stx[2])
    else if stx.getKind == ``croBefore then some (callTarget stx[4])
    else if implicitRequest template stx then some (callTarget stx[0])
    else none
  if let some target := target then
    if let .str (.str .anonymous receiver) method := target.getId then
      let env ← getEnv
      let receiver := Name.mkSimple receiver
      let method := Name.mkSimple method
      if receiver == `self then
        addEditorInfo target (templateKey owner ++ method)
      else if let some name := template.references.find? receiver then
        addFieldInfo target name method
      else if let some child := template.children.find? (fun child => child.name.getId == receiver) then
        if let some (implementation, _) := lookup (templates.getState env) scope child.implementation.getId then
          addEditorInfo target (templateKey implementation ++ method)
    else if implicitRequest template stx then
      addEditorInfo target (templateKey owner ++ target.getId)
  for child in stx.getArgs do
    addHandlerInfo owner scope template child

@[command_elab croReactive] private def elabReactive : CommandElab := fun declaration => do
  let `(command| reactive $name:ident $_:croBinder* : $_:ident
      where $_:croMember*) := declaration
    | throwUnsupportedSyntax
  let scope ← getCurrNamespace
  let fullName := scope ++ name.getId
  let env ← getEnv
  if (templates.getState env).contains fullName then
    throwErrorAt name "reactive definition '{fullName}' is already defined"
  let template ← parseTemplate declaration
  let key := templateKey fullName
  addEditorAnchor key name
    s!"CRO reactive definition `{fullName}` with interface `{template.interfaceName}`."
  for handler in template.handlers do
    if let some entry := template.operations.find? (fun entry => entry.name.getId == handler.name.getId) then
      addEditorAnchor (key ++ handler.name.getId) handler.name (← liftCoreM <| operationDoc fullName entry)
      addFieldInfo handler.name.raw template.interfaceName entry.name.getId
  modifyEnv (templates.addEntry · (fullName, template))
  for child in template.children do
    if let some (implementation, _) := lookup (templates.getState (← getEnv)) scope child.implementation.getId then
      addEditorInfo child.implementation.raw (templateKey implementation)
  for handler in template.handlers do
    addHandlerInfo fullName scope template handler.body.raw

private structure ObjectDecl where
  path : Name
  parent : Option Nat
  implementation : Name
  template : Template
  arguments : Array Ident
  deriving Inhabited

private partial def collectObjects (implementations : NameMap Template)
    (scope path : Name) (source : InstanceDecl) (parent : Option Nat) (ancestors : List Name)
    (objects : Array ObjectDecl) : CommandElabM (Array ObjectDecl) := do
  let some (implementation, template) := lookup implementations scope source.implementation.getId
    | throwErrorAt source.implementation "unknown reactive definition '{source.implementation.getId}'"
  if implementation ∈ ancestors then
    throwErrorAt source.implementation "recursive object instantiation through '{implementation}'"
  unless template.parameters.size == source.arguments.size do
    throwErrorAt source.implementation "expected {template.parameters.size} constructor arguments for '{implementation}'"
  let index := objects.size
  let mut result := objects.push { path, parent, implementation, template, arguments := source.arguments }
  for child in template.children do
    result ← collectObjects implementations implementation.getPrefix (path ++ child.name.getId)
      child (some index) (implementation :: ancestors) result
  return result

private inductive Binding where
  | reference (index : Nat)
  | input (index : Nat)
  | constant (name : Name)
  deriving Inhabited

private structure Object where
  declaration : ObjectDecl
  arguments : Array (Name × Binding)
  deriving Inhabited

private def bindObjects (declarations : Array ObjectDecl)
    (inputs : Array Binder) : CommandElabM (Array Object) := do
  let mut resolved : Array Object := #[]
  for node in declarations do
    let mut arguments := #[]
    for ((parameter, _), arg) in node.template.parameters.zip node.arguments do
      let name := arg.getId
      let binding : Option Binding := match node.parent with
        | none => (inputs.findIdx? (fun pair : Binder => pair.1.getId == name)).map Binding.input
        | some parent =>
          let enclosing := resolved[parent]!
          if name == `self then some (.reference parent)
          else if let some index := declarations.findIdx? (fun decl : ObjectDecl =>
              decl.path == enclosing.declaration.path ++ name) then some (.reference index)
          else (enclosing.arguments.find? (fun pair : Name × Binding => pair.1 == name)).map Prod.snd
      let binding ← match binding with
        | some binding => pure binding
        | none =>
          if (node.template.references.find? parameter.getId).isSome then
            throwErrorAt arg "unknown constructor argument '{name}'"
          let lexicalName := node.parent.map fun parent =>
            declarations[parent]!.implementation.getPrefix ++ name
          let candidates ← match lexicalName with
            | some qualified =>
              if (← getEnv).contains qualified then pure [(qualified, [])]
              else resolveGlobalName name (enableLog := false)
            | none => resolveGlobalName name (enableLog := false)
          match candidates.filterMap (fun (constant, projections) =>
            if projections.isEmpty then some constant else none) with
          | [constant] => pure (.constant constant)
          | [] => throwErrorAt arg "unknown constructor argument '{name}'"
          | _ => throwErrorAt arg "ambiguous constructor argument '{name}'"
      match binding, node.template.references.find? parameter.getId with
      | .reference index, some expected =>
        let actual := declarations[index]!.template.interfaceName
        unless actual == expected || (← getAllParentStructures actual).contains expected do
          throwErrorAt arg "object has interface '{actual}', expected '{expected}'"
      | .input _, none | .constant _, none => pure ()
      | _, _ => throwErrorAt arg "argument kind does not match parameter '{parameter.getId}'"
      arguments := arguments.push (parameter.getId, binding)
    resolved := resolved.push { declaration := node, arguments }
  return resolved

private structure Operation where
  owner : Nat
  signature : Signature
  handler : Handler
  deriving Inhabited

private structure Compilation where
  objects : Array Object
  operations : Array Operation
  inputs : Array Binder

private structure InputBinding where
  port : Ident
  operation : Nat

private def localIdent (stem : String) (index : Nat) : Ident :=
  mkIdent (Name.mkSimple (stem ++ toString index))

private def storeField (path : Name) (name : Name) : Ident :=
  mkIdent (Name.mkSimple (path.toString.replace "." "__" ++ "__" ++ name.toString))

private def stringTerm (value : String) : Term := ⟨Syntax.mkStrLit value⟩

private def methodTerm (model : Compilation) (operation : Operation) : CommandElabM Term := do
  let target := model.objects[operation.owner]!.declaration.path
  `((⟨$(stringTerm target.toString), $(stringTerm operation.signature.name.getId.toString)⟩ : CRO.Method))

private def inputBinder (model : Compilation) (index : Nat) :
    CommandElabM (TSyntax ``Lean.Parser.Term.bracketedBinderF) := do
  let (_, type) := model.inputs[index]!
  `(Lean.Parser.Term.bracketedBinderF| ($(localIdent "cro_input_" index) : $type))

private def withInputs (object : Object) (body : Term) : CommandElabM Term := do
  let mut result := body
  for ((name, value), (_, type)) in (object.arguments.zip object.declaration.template.parameters).reverse do
    let expression ← match value with
      | .input index => pure (localIdent "cro_input_" index)
      | .constant constant => pure (mkIdent constant)
      | .reference _ => continue
    result ← `(let $(mkIdent name) : $type := $expression; $result)
  return result

private def resolveCall (model : Compilation) (owner : Nat) (call : Syntax) :
    CommandElabM (Nat × Array Term) := do
  let target := callTarget call
  let arguments := if call.getKind == ``Lean.Parser.Term.app then
    call[1].getArgs.map (fun term => (⟨term⟩ : Term)) else #[]
  unless target.isIdent do
    throwErrorAt call "expected a call of the form object.operation arguments"
  let (receiver, method) ← match target.getId with
    | .str .anonymous method => pure (`self, method)
    | .str (.str .anonymous receiver) method => pure (Name.mkSimple receiver, method)
    | _ => throwErrorAt call "expected an operation name or object.operation"
  let object := model.objects[owner]!
  let destination :=
    if receiver == `self then some owner
    else if let some index := model.objects.findIdx? (fun candidate =>
        candidate.declaration.path == object.declaration.path ++ receiver) then some index
    else match object.arguments.find? (fun (name, _) => name == receiver) with
      | some (_, .reference index) => some index
      | _ => none
  let some destination := destination
    | throwErrorAt target "unknown reactive receiver '{receiver}'"
  if let some interfaceName := object.declaration.template.references.find? receiver then
    unless (findField? (← getEnv) interfaceName (Name.mkSimple method)).isSome do
      throwErrorAt target "unknown operation '{method}' on '{receiver}'"
  let some index := model.operations.findIdx? (fun operation =>
      operation.owner == destination && operation.signature.name.getId == Name.mkSimple method)
    | throwErrorAt target "unknown operation '{method}' on '{receiver}'"
  unless arguments.size == model.operations[index]!.signature.arguments.size do
    throwErrorAt call "wrong number of arguments for '{method}'"
  return (index, arguments)

private abbrev Edges := Array (Nat × CallKind)

private structure SendTiming where
  edge : Nat
  delay : Option Term
  deadline : Option Term

private structure Lowering where
  operations : Array Operation
  edges : Edges := #[]
  timings : Array SendTiming := #[]
  nextAction : Nat := 1

private structure InlineAction where
  captures : Array (Binder × Term)
  body : Term
  delay : Option Term
  deadline : Option Term

private def parseInline (stx : Syntax) : CommandElabM InlineAction := do
  let (captures, body, delay, deadline) ← match stx with
    | `(term| async Action $captures:croCapture* do $body:doSeq) => pure (captures, body, none, none)
    | `(term| after $delay:term Action $captures:croCapture* do $body:doSeq) =>
      pure (captures, body, some delay, none)
    | `(term| after $delay:term before $deadline:term Action $captures:croCapture* do $body:doSeq) =>
      pure (captures, body, some delay, some deadline)
    | _ => throwErrorAt stx "expected an inline Action followed by a do block"
  let captures ← captures.mapM fun capture => do
    let `(croCapture| ($name:ident : $type:term := $value:term)) := capture
      | throwErrorAt capture "expected a typed capture with a value"
    return ((name, type), value)
  return { captures, body := ← `(do $body:doSeq), delay, deadline }

private def resolveInput (model : Compilation) (binding : TSyntax `croInput) :
    CommandElabM InputBinding := do
  let `(croInput| input $port:ident := $target:ident) := binding
    | throwErrorAt binding "expected an input binding"
  let .str object method := target.getId
    | throwErrorAt target "expected a static path to a request"
  let some owner := model.objects.findIdx? (fun candidate => candidate.declaration.path == object)
    | throwErrorAt target "unknown input object '{object}'"
  let some operation := model.operations.findIdx? (fun operation =>
      operation.owner == owner && operation.signature.name.getId == Name.mkSimple method)
    | throwErrorAt target "unknown input request '{method}'"
  let signature := model.operations[operation]!.signature
  if signature.kind != .sync || !signature.arguments.isEmpty then
    throwErrorAt target "an input must bind to a parameterless Unit request"
  addEditorInfo target.raw (templateKey model.objects[owner]!.declaration.implementation ++ Name.mkSimple method)
  return { port, operation }

private def compileSend (model : Compilation) (index : Nat) (target : Operation)
    (arguments : Array Term) (delay deadline : Option Term) (site : Nat) :
    CommandElabM Syntax := do
  let message := mkIdent (`Message ++ (localIdent "action_" index).getId)
  let method ← methodTerm model target
  let send ← match delay, deadline with
    | some delay, some deadline =>
      `(CRO.scheduleWithDeadline $delay (some (CRO.sendDeadline $(quote site) $deadline))
          $method ($message $arguments*))
    | some delay, none => `(CRO.schedule $delay $method ($message $arguments*))
    | none, _ => `(CRO.enqueue $method ($message $arguments*))
  return send.raw

private partial def compileBody (model : Compilation) (source : Operation) (stx : Syntax) :
    StateT Lowering CommandElabM Syntax := do
  let object := model.objects[source.owner]!.declaration
  let timed := stx.getKind == ``croBefore
  let delayed := stx.getKind == ``croAfter || timed
  let implicit := implicitRequest object.template stx
  if stx.getKind == ``croInlineAsync || stx.getKind == ``croInlineAfter || stx.getKind == ``croInlineBefore then
    let action ← parseInline stx
    let binders := action.captures.map Prod.fst
    distinct (object.template.parameters.map Prod.fst ++ object.template.fields.map Field.name ++
      object.template.children.map InstanceDecl.name ++ #[mkIdent `self] ++ binders.map Prod.fst)
    let lowering ← get
    let index := lowering.operations.size
    let name := mkIdentFrom stx (source.signature.name.getId ++
      (localIdent "action" lowering.nextAction).getId)
    if lowering.operations.any (fun operation =>
        operation.owner == source.owner && operation.signature.name.getId == name.getId) then
      throwErrorAt stx "local Action name '{name.getId}' conflicts with a declared operation"
    let result : Term := ⟨(mkIdent ``Unit).raw⟩
    let target : Operation := {
      owner := source.owner
      signature := { name, arguments := binders.map Prod.snd, result, kind := .async }
      handler := { name, binders, result, body := action.body }
    }
    set { lowering with
      operations := lowering.operations.push target
      edges := lowering.edges.push (index, .async)
      timings := lowering.timings.push ⟨lowering.edges.size, action.delay, action.deadline⟩
      nextAction := lowering.nextAction + 1 }
    let delay ← action.delay.mapM fun delay => return (⟨← compileBody model source delay.raw⟩ : Term)
    let deadline ← action.deadline.mapM fun term => return (⟨← compileBody model source term.raw⟩ : Term)
    let arguments ← action.captures.mapM fun (_, value) =>
      return (⟨← compileBody model source value.raw⟩ : Term)
    compileSend model index target arguments delay deadline lowering.edges.size
  else if stx.getKind == ``croSync || stx.getKind == ``croAsync || delayed || implicit then
    let targetPosition := if implicit then 0 else if timed then 4 else if delayed then 2 else 1
    let (index, arguments) ← resolveCall model source.owner stx[targetPosition]
    let kind := if implicit || stx.getKind == ``croSync then CallKind.sync else CallKind.async
    let target := model.operations[index]!
    unless kind == target.signature.kind do
      throwErrorAt stx "sync requires a Request and async requires an Action (after also requires an Action)"
    let site := (← get).edges.size
    let delay : Option Term := if delayed then some ⟨stx[1]⟩ else none
    let declared := target.handler.deadline
    if timed && declared.isSome then
      throwErrorAt stx[3] "the target action already declares its deadline"
    let deadline : Option Term := if timed then some ⟨stx[3]⟩ else declared
    modify fun lowering => { lowering with
      edges := lowering.edges.push (index, kind)
      timings := if kind == .async then lowering.timings.push ⟨site, delay, deadline⟩
        else lowering.timings }
    let arguments ← arguments.mapM fun arg => return (⟨← compileBody model source arg.raw⟩ : Term)
    match kind with
    | .sync =>
      let inputs := model.inputs.mapIdx (fun i _ => (⟨(localIdent "cro_input_" i).raw⟩ : Term))
      let call ← `($(localIdent "cro_handler_" index) $inputs* $arguments*)
      if implicit then
        return (← `(doElem| $call:term)).raw
      return call.raw
    | .async =>
      let delay ← delay.mapM fun term => return (⟨← compileBody model source term.raw⟩ : Term)
      if declared.isSome then
        let inputs := model.inputs.mapIdx (fun i _ => (⟨(localIdent "cro_input_" i).raw⟩ : Term))
        let locals := arguments.mapIdx (fun i _ => (⟨(localIdent "cro_send_arg_" i).raw⟩ : Term))
        let deadline ← `($(localIdent "cro_deadline_" index) $inputs* $locals*)
        let delay ← match delay with
          | some delay => pure delay
          | none => `(0)
        let send ← compileSend model index target locals (some delay) (some deadline) site
        let send : Term ← ((arguments.zip locals).zip target.signature.arguments).foldrM
          (fun ((argument, localArg), type) (body : Term) => do
            let binder : Ident := ⟨localArg.raw⟩
            `(let $binder:ident : $type := $argument; $body)) ⟨send⟩
        if !delayed then
          return (← `($send *> pure ())).raw
        return send.raw
      let deadline ← deadline.mapM fun term => return (⟨← compileBody model source term.raw⟩ : Term)
      compileSend model index target arguments delay deadline site
  else if let some field := object.template.fields.find? (fun field =>
      stx.getKind == ``Lean.Parser.Term.doReassign &&
        stx[0][0][0].isIdent && stx[0][0][0].getId == field.name.getId) then
    let fieldName := storeField object.path field.name.getId
    let update ← `(Lean.Parser.Term.structInstLVal| $fieldName:ident)
    let value : Term := ⟨← compileBody model source stx[0][4]⟩
    return (← `(doElem| do
      let nextValue ← pure $value
      CRO.updateStore (fun store => { store with $update := nextValue })) : TSyntax `doElem).raw
  else if let some field := object.template.fields.find? (fun field =>
      stx.isIdent && stx.getId == field.name.getId) then
    let projection := mkIdent (`Store ++ (storeField object.path field.name.getId).getId)
    return (← `((← CRO.readField $projection)) : Term).raw
  else
    match stx with
    | .node info kind args => return .node info kind (← args.mapM (compileBody model source))
    | other => return other

private def orderOperations (model : Compilation) (edges : Array Edges) :
    CommandElabM (Array Nat) := do
  let mut order := #[]
  for _ in [:model.operations.size] do
    let some index := (List.range model.operations.size).find? fun index =>
        !order.contains index && edges[index]!.all (fun (target, kind) =>
          kind != .sync || order.contains target)
      | let remaining := (List.range model.operations.size).filter (!order.contains ·)
        let names := remaining.map fun i =>
          let operation := model.operations[i]!
          s!"{model.objects[operation.owner]!.declaration.path}.{operation.signature.name.getId}"
        throwError "synchronous call cycle blocks {String.intercalate ", " names}"
    order := order.push index
  return order

/-- Bound a closed, straight-line native program using a weight per queued action.
    The native compiler checks the straight-line restriction before using this bound. -/
private def nativeQueueCapacity (startup : Nat) (order : Array Nat) (edges : Array Edges) :
    Option Nat := Id.run do
  let mut sends : Array (Array Nat) := Array.replicate edges.size #[]
  for index in order do
    let outgoing := edges[index]!.foldl (fun acc (target, kind) =>
      if kind == .sync then acc ++ sends[target]! else acc.push target) #[]
    sends := sends.set! index outgoing
  let mut reachable := sends[startup]!.toList.eraseDups.toArray
  for _ in [:edges.size] do
    for action in reachable do
      for target in sends[action]! do
        unless reachable.contains target do reachable := reachable.push target
  let weightOf (weights : Array Nat) (actions : Array Nat) :=
    actions.foldl (fun sum action => sum + weights[action]!) 0
  let mut weights := Array.replicate edges.size 1
  for _ in [:reachable.size] do
    let previous := weights
    for action in reachable do
      weights := weights.set! action (max 1 (weightOf previous sends[action]!))
  if reachable.all (fun action => weightOf weights sends[action]! ≤ weights[action]!) then
    return some (weightOf weights sends[startup]!)
  return none

private def compileStore (model : Compilation)
    (inputs : Array (TSyntax ``Lean.Parser.Term.bracketedBinderF)) :
    CommandElabM (Array Command) := do
  let mut names := #[]
  let mut fields := #[]
  let mut values := #[]
  for object in model.objects do
    for field in object.declaration.template.fields do
      let name := storeField object.declaration.path field.name.getId
      let type := field.type
      names := names.push name
      fields := fields.push (← `(Lean.Parser.Command.structSimpleBinder| $name:ident : $type:term))
      values := values.push (← withInputs object field.initial)
  distinct names
  let store ← `(command|
    structure $(mkIdent `Store) where
      $[$fields:structSimpleBinder]*)
  let initial ← `(command|
    def $(mkIdent `initial) $inputs:bracketedBinder* : CRO.Machine $(mkIdent `Store) $(mkIdent `Message) :=
      CRO.Machine.initial ⟨$values,*⟩)
  return #[store, initial]

private def compileMessages (model : Compilation) : CommandElabM Command := do
  let mut constructors := #[]
  for index in [:model.operations.size] do
    let sig := model.operations[index]!.signature
    if sig.kind == .async then
      let name := localIdent "action_" index
      let params ← sig.arguments.mapIdxM fun i type =>
        `(Lean.Parser.Term.bracketedBinderF| ($(localIdent "payload_" i) : $type))
      constructors := constructors.push (← `(Lean.Parser.Command.ctor| | $name:ident $params:bracketedBinder*))
  `(command| inductive $(mkIdent `Message) where $constructors:ctor*)

private def compileActionDeadline (model : Compilation) (index : Nat)
    (inputs : Array (TSyntax ``Lean.Parser.Term.bracketedBinderF)) (deadline : Term) :
    CommandElabM Command := do
  let operation := model.operations[index]!
  let args ← operation.handler.binders.mapM fun (name, type) =>
    `(Lean.Parser.Term.bracketedBinderF| ($name : $type))
  let deadline ← withInputs model.objects[operation.owner]! deadline
  `(command| private def $(localIdent "cro_deadline_" index)
    $inputs:bracketedBinder* $args:bracketedBinder* : Nat := $deadline)

private def compileOperation (model : Compilation) (index : Nat) (body : Term)
    (inputs : Array (TSyntax ``Lean.Parser.Term.bracketedBinderF)) (inputTerms : Array Term) :
    CommandElabM (Array Command) := do
  let operation := model.operations[index]!
  let handler := operation.handler
  let name := localIdent "cro_handler_" index
  let args ← handler.binders.mapM fun (name, type) =>
    `(Lean.Parser.Term.bracketedBinderF| ($name : $type))
  let body ← withInputs model.objects[operation.owner]! body
  let method ← methodTerm model operation
  let implementation ← `(command|
    private def $name $inputs:bracketedBinder* $args:bracketedBinder* :
        CRO.Execution $(mkIdent `Store) $(mkIdent `Message) $(handler.result) :=
      CRO.observe $method $body)
  let mut expected ← `(CRO.Execution $(mkIdent `Store) $(mkIdent `Message) $(operation.signature.result))
  for type in operation.signature.arguments.reverse do
    expected ← `($type → $expected)
  let check ← `(command| example $inputs:bracketedBinder* : $expected := $name $inputTerms*)
  return #[implementation, check]

private def compileScheduler (model : Compilation) (startup : Nat)
    (inputs : Array (TSyntax ``Lean.Parser.Term.bracketedBinderF)) (inputTerms : Array Term) :
    CommandElabM (Array Command) := do
  let mut branches := #[]
  for index in [:model.operations.size] do
    let signature := model.operations[index]!.signature
    if signature.kind == .async then
      let message := localIdent "action_" index
      let arguments := signature.arguments.mapIdx fun i _ => (⟨(localIdent "payload_" i).raw⟩ : Term)
      let handler := localIdent "cro_handler_" index
      branches := branches.push (← `(Lean.Parser.Term.matchAltExpr|
        | .$message $arguments* => $handler $inputTerms* $arguments*))
  let dispatchBody ← if branches.isEmpty then `(fun message => nomatch message)
    else `(fun message => match message with $branches:matchAlt*)
  let dispatch ← `(command|
    def $(mkIdent `dispatch) $inputs:bracketedBinder* : $(mkIdent `Message) → CRO.Execution $(mkIdent `Store) $(mkIdent `Message) Unit :=
      $dispatchBody)
  let result := model.operations[startup]!.signature.result
  let start ← `(command|
    def $(mkIdent `start) $inputs:bracketedBinder* : CRO.Execution $(mkIdent `Store) $(mkIdent `Message) $result :=
      $(localIdent "cro_handler_" startup) $inputTerms*)
  let run ← `(command|
    def $(mkIdent `run) $inputs:bracketedBinder* (steps : Nat) : ($result × Nat) × CRO.Machine $(mkIdent `Store) $(mkIdent `Message) :=
      let startupAndDrain : CRO.Execution $(mkIdent `Store) $(mkIdent `Message) ($result × Nat) := do
        let result ← ($(mkIdent `start) $inputTerms*)
        let count ← CRO.drain ($(mkIdent `dispatch) $inputTerms*) steps
        return (result, count)
      startupAndDrain.run ($(mkIdent `initial) $inputTerms*))
  return #[dispatch, start, run]

private def compileInputs (bindings : Array InputBinding)
    (parameters : Array (TSyntax ``Lean.Parser.Term.bracketedBinderF)) (inputTerms : Array Term) :
    CommandElabM (Array Command) :=
  bindings.mapM fun binding => do
    let name : Ident := binding.port
    let port := stringTerm binding.port.getId.toString
    let handler := localIdent "cro_handler_" binding.operation
    `(command|
      def $name:ident $parameters:bracketedBinder* :
          CRO.Execution $(mkIdent `Store) $(mkIdent `Message) Unit :=
        CRO.receiveInput $port ($handler $inputTerms*))

private def buildModel (model : Compilation) (startup : Nat) (edges : Array Edges)
    (bindings : Array InputBinding) : Model := Id.run do
  let method (index : Nat) : Method :=
    let operation := model.operations[index]!
    ⟨model.objects[operation.owner]!.declaration.path.toString,
      operation.signature.name.getId.toString⟩
  let objects := model.objects.toList.map fun object =>
    let links := object.arguments.toList.filterMap fun (name, value) =>
      match value with
      | .reference index => some (name.toString, model.objects[index]!.declaration.path.toString)
      | .input _ | .constant _ => none
    ⟨object.declaration.path.toString, object.declaration.implementation.toString, links⟩
  let indices := List.range model.operations.size
  let methods := indices.map fun index =>
    let operation := model.operations[index]!
    ⟨method index, operation.signature.kind,
      !model.objects[operation.owner]!.declaration.template.fields.isEmpty⟩
  let calls := indices.flatMap fun index =>
    edges[index]!.toList.eraseDups.map fun (target, kind) => ⟨method index, method target, kind⟩
  let inputs := bindings.toList.map fun binding =>
    (binding.port.getId.toString, method binding.operation)
  return ⟨objects, methods, calls, method startup, inputs⟩

private def emitConstant {α : Type} [ToExpr α] (name : Name) (value : α) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl {
    name
    levelParams := []
    type := toTypeExpr α
    value := toExpr value
    hints := .abbrev
    safety := .safe
  }

-- Read the actual elaborated deadline, so local bindings cannot be confused with globals.
private def staticDeadline (systemName : Name) (source site : Nat) :
    CommandElabM (Option Nat) := do
  let env ← getEnv
  let handler := mkPrivateName env (systemName ++ (localIdent "cro_handler_" source).getId)
  let some body := (env.find? handler).bind ConstantInfo.value? | return none
  let atSite (expr : Expr) : Option Expr := do
    unless expr.isAppOfArity ``scheduleWithDeadline 6 do failure
    let deadline := expr.getAppArgs[3]!
    unless deadline.isAppOfArity ``Option.some 2 do failure
    let tagged := deadline.getAppArgs[1]!
    unless tagged.isAppOfArity ``sendDeadline 2 do failure
    let marker := tagged.getAppArgs[0]!
    let index := if marker.isAppOfArity ``OfNat.ofNat 3 then marker.getAppArgs[1]! else marker
    unless index.rawNatLit? == some site do failure
    return tagged.getAppArgs[1]!
  liftTermElabM do
    let body ← Meta.zetaReduce body
    let inspect (expr : Expr) : StateT (Option Nat) MetaM TransformStep := do
      if let some duration := atSite expr then
        let value ← Meta.withTransparency .all do
          Meta.getNatValue? (← Meta.whnf duration)
        set value
      return .continue
    return (← (Meta.transform body (pre := inspect)).run none).2

private def compileSRP (systemName : Name) (model : Model) (edges : Array Edges)
    (timings : Array (Array SendTiming)) : CommandElabM SRPPlan := do
  let methods := model.methods.toArray
  let mut sends := []
  for source in [:edges.size] do
    for timing in timings[source]! do
      let (target, _) := edges[source]![timing.edge]!
      let deadline ← if timing.deadline.isNone then pure TaskDeadline.infinite
        else match ← staticDeadline systemName source timing.edge with
          | none => pure .unresolved
          | some duration => pure (.finite duration)
      sends := (methods[source]!.method, methods[target]!.method, deadline) :: sends
  match model.analyzeSRP sends.reverse with
  | .ok plan => return plan
  | .error unresolved =>
    let methods := unresolved.map fun method => s!"{method.object}.{method.name}"
    throwError "SRP requires a compile-time relative deadline for {String.intercalate ", " methods}"

@[command_elab croSystem] private def elabSystem : CommandElab := fun declaration => do
  let `(command| system $name:ident $params:croBinder* where root :=
      $implementation:ident $arguments:ident* $ports:croInput*) := declaration
    | throwUnsupportedSyntax
  let inputs ← params.mapM parseBinder
  distinct (inputs.map Prod.fst)
  let env ← getEnv
  let scope ← getCurrNamespace
  let declarations ← collectObjects (templates.getState env) scope `root
    { name := mkIdent `root, implementation, arguments } none [] #[]
  addEditorInfo implementation.raw (templateKey declarations[0]!.implementation)
  let objects ← bindObjects declarations inputs
  let mut operations := #[]
  for owner in [:objects.size] do
    let template := objects[owner]!.declaration.template
    for signature in template.operations do
      let some handler := template.handlers.find? (fun handler =>
          handler.name.getId == signature.name.getId)
        | throwErrorAt name "internal error: missing operation '{signature.name.getId}'"
      operations := operations.push { owner, signature, handler }
  let model : Compilation := { objects, operations, inputs }
  let bindings ← ports.mapM (resolveInput model)
  distinct (bindings.map InputBinding.port ++
    #[mkIdent `initial, mkIdent `start, mkIdent `run, mkIdent `dispatch, mkIdent `model,
      mkIdent `Store, mkIdent `Message, mkIdent `backendIR, mkIdent `srp])
  let some startup := operations.findIdx? (fun operation =>
      operation.owner == 0 && operation.signature.name.getId == `run &&
      operation.signature.kind == .sync && operation.signature.arguments.isEmpty)
    | throwErrorAt implementation "the root needs a parameterless run request"
  let inputBinders ← (List.range inputs.size).toArray.mapM (inputBinder model)
  let inputTerms := inputs.mapIdx fun i _ => (⟨(localIdent "cro_input_" i).raw⟩ : Term)
  let mut bodies := #[]
  let mut edges := #[]
  let mut timings := #[]
  let mut cursor := 0
  while cursor < operations.size do
    let operation := operations[cursor]!
    let expression ← `(doElem| $(operation.handler.body):term)
    let body ← `(do $expression:doElem)
    let (body, lowered) ← (compileBody model operation body.raw).run { operations }
    operations := lowered.operations
    bodies := bodies.push (⟨body⟩ : Term)
    edges := edges.push lowered.edges
    timings := timings.push lowered.timings
    cursor := cursor + 1
  let model := { model with operations }
  let order ← orderOperations model edges
  let #[store, initial] ← compileStore model inputBinders
    | throwError "internal error: could not generate system storage"
  let mut commands := #[store, ← compileMessages model, initial]
  for index in [:model.operations.size] do
    if let some deadline := model.operations[index]!.handler.deadline then
      commands := commands.push (← compileActionDeadline model index inputBinders deadline)
  for index in order do
    commands := commands ++ (← compileOperation model index bodies[index]! inputBinders inputTerms)
  commands := commands ++ (← compileScheduler model startup inputBinders inputTerms)
  commands := commands ++ (← compileInputs bindings inputBinders inputTerms)
  let termText (term : Term) : CommandElabM Json := do
    return toJson ((← liftCoreM <| Lean.PrettyPrinter.ppTerm term).pretty)
  let objects ← model.objects.mapM fun object => do
    let fields ← object.declaration.template.fields.mapM fun field => do
      return Json.mkObj [("name", toJson field.name.getId.toString),
        ("type", ← termText field.type), ("initial", ← termText field.initial)]
    let arguments := object.arguments.map fun (name, binding) =>
      let target := match binding with
        | .reference index => ("object", toJson index)
        | .input index => ("input", toJson index)
        | .constant constant => ("constant", toJson constant.toString)
      Json.mkObj [("name", toJson name.toString), target]
    return Json.mkObj [("path", toJson object.declaration.path.toString),
      ("implementation", toJson object.declaration.implementation.toString),
      ("parent", toJson object.declaration.parent),
      ("fields", toJson fields), ("arguments", toJson arguments)]
  let exportedOperations ← model.operations.mapIdxM fun i operation => do
    let arguments ← operation.handler.binders.mapM fun (binder, type) => do
      return Json.mkObj [("name", toJson binder.getId.toString), ("type", ← termText type)]
    let exportedEdges ← edges[i]!.mapIdxM fun edge (target, kind) => do
      let timing := timings[i]!.find? (·.edge == edge)
      let delay ← (timing.bind SendTiming.delay).mapM termText
      let deadline ← (timing.bind SendTiming.deadline).mapM termText
      return Json.mkObj [("target", toJson target), ("async", toJson (kind == CallKind.async)),
        ("delay", delay.getD Json.null), ("deadline", deadline.getD Json.null)]
    return Json.mkObj [("owner", toJson operation.owner),
      ("name", toJson operation.signature.name.getId.toString),
      ("action", toJson (operation.signature.kind == .async)),
      ("arguments", toJson arguments), ("result", ← termText operation.signature.result),
      ("body", ← termText operation.handler.body), ("lowered", ← termText bodies[i]!),
      ("edges", toJson exportedEdges)]
  let inputs ← inputs.mapM fun (name, type) => do
    return Json.mkObj [("name", toJson name.getId.toString), ("type", ← termText type)]
  let ports := bindings.map fun binding =>
    Json.mkObj [("name", toJson binding.port.getId.toString), ("operation", toJson binding.operation)]
  let capacity := if ports.isEmpty then nativeQueueCapacity startup order edges else none
  let serialized := (Json.mkObj [("version", toJson (1 : Nat)), ("objects", toJson objects),
    ("operations", toJson exportedOperations), ("inputs", toJson inputs), ("ports", toJson ports),
    ("startup", toJson startup), ("queueCapacity", toJson capacity)]).compress
  commands := commands.push (← `(command| def $(mkIdent `backendIR) : String := $(stringTerm serialized)))
  elabCommand (← `(command| namespace $name))
  try
    elabCommand (mkNullNode (commands.map TSyntax.raw))
    let systemName ← getCurrNamespace
    let systemModel := buildModel model startup edges bindings
    let plan ← compileSRP systemName systemModel edges timings
    emitConstant (systemName ++ `model) systemModel
    emitConstant (systemName ++ `srp) plan
  finally
    elabCommand (← `(command| end $name))

end CRO
