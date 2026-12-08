import LeanCro.Execution

open Lean Elab Command

namespace CRO

declare_syntax_cat croBinder
syntax ppHardSpace "(" ident " : " term ")" : croBinder

declare_syntax_cat croSignature
syntax ident " : " term : croSignature

declare_syntax_cat croMember
syntax ident croBinder* " : " term " := " term : croMember
syntax ident " := " ident many(colGt ident) : croMember

declare_syntax_cat croInput
syntax "input " ident " := " ident : croInput

syntax (name := croInterface) "interface " ident " where " many1Indent(ppLine croSignature) : command
syntax (name := croReactive) "reactive " ident croBinder* " implements " ident
  " where " many1Indent(ppLine croMember) : command
syntax (name := croSystem) "system " ident croBinder* " where"
  ppLine "root " " := " ident many(colGt ident) (ppLine croInput)* : command

syntax (name := croSync) "sync " term : term
syntax (name := croAsync) "async " term : term
syntax (name := croAfter) "after " term:max term : term

declare_syntax_cat croCapture
syntax ppHardSpace "(" ident " : " term " := " term ")" : croCapture
syntax (name := croInlineAsync) (priority := high)
  ppAllowUngrouped "async " &"Action " croCapture* " do " doSeq : term
syntax (name := croInlineAfter) (priority := high)
  ppAllowUngrouped "after " term:max &"Action " croCapture* " do " doSeq : term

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
  deriving Inhabited

private structure InstanceDecl where
  name : Ident
  implementation : Ident
  arguments : Array Ident
  deriving Inhabited

private structure Template where
  parameters : Array Binder
  interfaceName : Name
  fields : Array Field
  handlers : Array Handler
  children : Array InstanceDecl
  deriving Inhabited

-- The raw declarations are retained across imports. A system elaborates them with
-- the concrete object identities and then lets Lean check the generated handlers.
private initialize interfaces : SimplePersistentEnvExtension (Name × Array Syntax)
    (NameMap (Array Syntax)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (name, signatures) => state.insert name signatures
    addImportedFn := fun entries =>
      entries.foldl (fun state entries => entries.foldl
        (fun state (name, signatures) => state.insert name signatures) state) {}
  }

private initialize templates : SimplePersistentEnvExtension (Name × Syntax) (NameMap Syntax) ←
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

private def interfaceKey (name : Name) : Name := .str `interfaces name.toString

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

private def displayTerm (term : Term) : String :=
  (term.raw.reprint.getD "").trimAscii.toString

private def operationDoc (owner : Name) (signature : Signature) : String :=
  let arguments := signature.arguments.toList.map displayTerm
  let result := if signature.kind == .sync then "Request " ++ displayTerm signature.result else "Action"
  let kind := if signature.kind == .sync then "Synchronous request" else "Asynchronous action"
  let type := String.intercalate " → " (arguments ++ [result])
  s!"{kind} on `{owner}`.\n\n```lean\n{signature.name.getId} : {type}\n```"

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
  if type.raw.isIdent && type.raw.getId == `Action then
    some (.async, ⟨(mkIdent ``Unit).raw⟩)
  else if type.raw.getKind == ``Lean.Parser.Term.app && type.raw[0].isIdent &&
      type.raw[0].getId == `Request && type.raw[1].getArgs.size == 1 then
    some (.sync, ⟨type.raw[1][0]⟩)
  else none

private partial def signature (name : Ident) (type : Term) (arguments : Array Term := #[]) :
    CommandElabM Signature := do
  if type.raw.getKind == ``Lean.Parser.Term.arrow then
    signature name ⟨type.raw[2]⟩ (arguments.push ⟨type.raw[0]⟩)
  else if let some (kind, result) := operationType type then
    return { name, arguments, result, kind }
  else
    throwErrorAt type "expected Request with a result type, or Action"

private def parseInterface (members : Array Syntax) : CommandElabM (Array Signature) := do
  members.mapM fun member => do
    let `(croSignature| $name:ident : $type:term) := member
      | throwErrorAt member "expected an interface operation"
    signature name type

private def parseTemplate (declaration : Syntax) (scope : Name)
    (known : NameMap (Array Syntax)) : CommandElabM Template := do
  let `(command| reactive $_:ident $params:croBinder* implements $iface:ident
      where $members:croMember*) := declaration
    | throwErrorAt declaration "expected a reactive definition"
  let some (interfaceName, entries) := lookup known scope iface.getId
    | throwErrorAt iface "unknown interface '{iface.getId}'"
  let expected ← parseInterface entries
  let parameters ← params.mapM parseBinder
  let mut fields := #[]
  let mut handlers := #[]
  let mut children := #[]
  for member in members do
    match member with
    | `(croMember| $name:ident := $implementation:ident $arguments:ident*) =>
      children := children.push { name, implementation, arguments }
    | `(croMember| $name:ident $args:croBinder* : $type:term := $body:term) =>
      if let some (kind, result) := operationType type then
        let some entry := expected.find? (fun entry => entry.name.getId == name.getId)
          | throwErrorAt name "operation '{name.getId}' is absent from interface '{interfaceName}'"
        if entry.kind != kind || entry.arguments.size != args.size then
          throwErrorAt name "operation '{name.getId}' has a different kind or arity from its interface"
        let binders ← args.mapM parseBinder
        distinct (binders.map Prod.fst)
        handlers := handlers.push { name, binders, result, body }
      else
        unless args.isEmpty do
          throwErrorAt name "state fields do not take parameters"
        fields := fields.push { name, type, initial := body }
    | _ => throwErrorAt member "expected a state field, handler, or static child"
  distinct (parameters.map Prod.fst ++ fields.map Field.name ++ handlers.map Handler.name ++
    children.map InstanceDecl.name ++ #[mkIdent `self])
  for entry in expected do
    unless handlers.any (fun handler => handler.name.getId == entry.name.getId) do
      throwErrorAt iface "implementation is missing operation '{entry.name.getId}'"
  for handler in handlers do
    distinct (parameters.map Prod.fst ++ fields.map Field.name ++ handler.binders.map Prod.fst)
  return { parameters, interfaceName, fields, handlers, children }

private def callTarget (call : Syntax) : Syntax :=
  if call.getKind == ``Lean.Parser.Term.app then call[0] else call

private partial def addHandlerInfo (owner scope : Name) (template : Template) (stx : Syntax) :
    CommandElabM Unit := do
  let target :=
    if stx.getKind == ``croSync || stx.getKind == ``croAsync then some (callTarget stx[1])
    else if stx.getKind == ``croAfter then some (callTarget stx[2])
    else none
  if let some target := target then
    if let .str (.str .anonymous receiver) method := target.getId then
      let env ← getEnv
      let receiver := Name.mkSimple receiver
      let method := Name.mkSimple method
      if receiver == `self then
        addEditorInfo target (templateKey owner ++ method)
      else if let some (_, type) := template.parameters.find? (fun p => p.1.getId == receiver) then
        if let some iface := referenceInterface type then
          if let some (name, _) := lookup (interfaces.getState env) scope iface.getId then
            addEditorInfo target (interfaceKey name ++ method)
      else if let some child := template.children.find? (fun child => child.name.getId == receiver) then
        if let some (implementation, _) := lookup (templates.getState env) scope child.implementation.getId then
          addEditorInfo target (templateKey implementation ++ method)
  for child in stx.getArgs do
    addHandlerInfo owner scope template child

@[command_elab croInterface] private def elabInterface : CommandElab := fun declaration => do
  let `(command| interface $name:ident where $members:croSignature*) := declaration
    | throwUnsupportedSyntax
  let entries ← parseInterface (members.map TSyntax.raw)
  distinct (entries.map Signature.name)
  let fullName := (← getCurrNamespace) ++ name.getId
  if (interfaces.getState (← getEnv)).contains fullName then
    throwErrorAt name "interface '{fullName}' is already defined"
  addEditorAnchor (interfaceKey fullName) name s!"CRO interface `{fullName}`."
  for entry in entries do
    addEditorAnchor (interfaceKey fullName ++ entry.name.getId) entry.name (operationDoc fullName entry)
  modifyEnv (interfaces.addEntry · (fullName, members.map TSyntax.raw))

@[command_elab croReactive] private def elabReactive : CommandElab := fun declaration => do
  let `(command| reactive $name:ident $_:croBinder* implements $iface:ident
      where $_:croMember*) := declaration
    | throwUnsupportedSyntax
  let scope ← getCurrNamespace
  let fullName := scope ++ name.getId
  let env ← getEnv
  if (templates.getState env).contains fullName then
    throwErrorAt name "reactive definition '{fullName}' is already defined"
  let known := interfaces.getState env
  let template ← parseTemplate declaration scope known
  let key := templateKey fullName
  addEditorAnchor key name
    s!"CRO reactive definition `{fullName}` implementing `{template.interfaceName}`."
  let entries ← parseInterface ((known.find? template.interfaceName).getD #[])
  for handler in template.handlers do
    if let some entry := entries.find? (fun entry => entry.name.getId == handler.name.getId) then
      addEditorAnchor (key ++ handler.name.getId) handler.name (operationDoc fullName entry)
      addEditorInfo handler.name.raw (interfaceKey template.interfaceName ++ entry.name.getId)
  modifyEnv (templates.addEntry · (fullName, declaration))
  addEditorInfo iface.raw (interfaceKey template.interfaceName)
  for (_, type) in template.parameters do
    if let some ref := referenceInterface type then
      if let some (name, _) := lookup known scope ref.getId then
        addEditorInfo ref.raw (interfaceKey name)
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

private partial def collectObjects (implementations : NameMap Syntax) (known : NameMap (Array Syntax))
    (scope path : Name) (source : InstanceDecl) (parent : Option Nat) (ancestors : List Name)
    (objects : Array ObjectDecl) : CommandElabM (Array ObjectDecl) := do
  let some (implementation, definition) := lookup implementations scope source.implementation.getId
    | throwErrorAt source.implementation "unknown reactive definition '{source.implementation.getId}'"
  if implementation ∈ ancestors then
    throwErrorAt source.implementation "recursive object instantiation through '{implementation}'"
  let template ← parseTemplate definition implementation.getPrefix known
  unless template.parameters.size == source.arguments.size do
    throwErrorAt source.implementation "expected {template.parameters.size} constructor arguments for '{implementation}'"
  let index := objects.size
  let mut result := objects.push { path, parent, implementation, template, arguments := source.arguments }
  for child in template.children do
    result ← collectObjects implementations known implementation.getPrefix (path ++ child.name.getId)
      child (some index) (implementation :: ancestors) result
  return result

private inductive Binding where
  | reference (index : Nat)
  | input (index : Nat)
  deriving Inhabited

private structure Object where
  declaration : ObjectDecl
  arguments : Array (Name × Binding)
  deriving Inhabited

private def bindObjects (known : NameMap (Array Syntax)) (declarations : Array ObjectDecl)
    (inputs : Array Binder) : CommandElabM (Array Object) := do
  let mut resolved : Array Object := #[]
  for node in declarations do
    let mut arguments := #[]
    for ((parameter, type), arg) in node.template.parameters.zip node.arguments do
      let name := arg.getId
      let binding : Option Binding := match node.parent with
        | none => (inputs.findIdx? (fun pair : Binder => pair.1.getId == name)).map Binding.input
        | some parent =>
          let enclosing := resolved[parent]!
          if name == `self then some (.reference parent)
          else if let some index := declarations.findIdx? (fun decl : ObjectDecl =>
              decl.path == enclosing.declaration.path ++ name) then some (.reference index)
          else (enclosing.arguments.find? (fun pair : Name × Binding => pair.1 == name)).map Prod.snd
      let some binding := binding
        | throwErrorAt arg "unknown constructor argument '{name}'"
      match binding, referenceInterface type with
      | .reference index, some interfaceRef =>
        let some (expected, _) := lookup known node.implementation.getPrefix interfaceRef.getId
          | throwErrorAt interfaceRef "unknown interface '{interfaceRef.getId}'"
        let actual := declarations[index]!.template.interfaceName
        if actual != expected then
          throwErrorAt arg "object implements '{actual}', expected '{expected}'"
      | .input _, none => pure ()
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
    if let .input index := value then
      result ← `(let $(mkIdent name) : $type := $(localIdent "cro_input_" index); $result)
  return result

private def resolveCall (model : Compilation) (owner : Nat) (call : Syntax) :
    CommandElabM (Nat × Array Term) := do
  let target := callTarget call
  let arguments := if call.getKind == ``Lean.Parser.Term.app then
    call[1].getArgs.map (fun term => (⟨term⟩ : Term)) else #[]
  unless target.isIdent do
    throwErrorAt call "expected a call of the form object.operation arguments"
  let .str (.str .anonymous receiver) method := target.getId
    | throwErrorAt call "expected a named object or self followed by an operation"
  let object := model.objects[owner]!
  let receiver := Name.mkSimple receiver
  let destination :=
    if receiver == `self then some owner
    else if let some index := model.objects.findIdx? (fun candidate =>
        candidate.declaration.path == object.declaration.path ++ receiver) then some index
    else match object.arguments.find? (fun (name, _) => name == receiver) with
      | some (_, .reference index) => some index
      | _ => none
  let some destination := destination
    | throwErrorAt target "unknown reactive receiver '{receiver}'"
  let some index := model.operations.findIdx? (fun operation =>
      operation.owner == destination && operation.signature.name.getId == Name.mkSimple method)
    | throwErrorAt target "unknown operation '{method}' on '{receiver}'"
  unless arguments.size == model.operations[index]!.signature.arguments.size do
    throwErrorAt call "wrong number of arguments for '{method}'"
  return (index, arguments)

private abbrev Edges := Array (Nat × CallKind)

private structure Lowering where
  operations : Array Operation
  edges : Edges := #[]
  nextAction : Nat := 1

private structure InlineAction where
  captures : Array (Binder × Term)
  body : Term
  delay : Option Term

private def parseInline (stx : Syntax) : CommandElabM InlineAction := do
  let (captures, body, delay) ← match stx with
    | `(term| async Action $captures:croCapture* do $body:doSeq) => pure (captures, body, none)
    | `(term| after $delay:term Action $captures:croCapture* do $body:doSeq) =>
      pure (captures, body, some delay)
    | _ => throwErrorAt stx "expected an inline Action followed by a do block"
  let captures ← captures.mapM fun capture => do
    let `(croCapture| ($name:ident : $type:term := $value:term)) := capture
      | throwErrorAt capture "expected a typed capture with a value"
    return ((name, type), value)
  return { captures, body := ← `(do $body:doSeq), delay }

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
    (arguments : Array Term) (delay : Option Term) : CommandElabM Syntax := do
  let message := mkIdent (`Message ++ (localIdent "action_" index).getId)
  let method ← methodTerm model target
  let send ← match delay with
    | some delay => `(CRO.schedule $delay $method ($message $arguments*))
    | none => `(CRO.enqueue $method ($message $arguments*))
  return send.raw

private partial def compileBody (model : Compilation) (source : Operation) (stx : Syntax) :
    StateT Lowering CommandElabM Syntax := do
  let object := model.objects[source.owner]!.declaration
  let delayed := stx.getKind == ``croAfter
  if stx.getKind == ``croInlineAsync || stx.getKind == ``croInlineAfter then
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
      nextAction := lowering.nextAction + 1 }
    let delay ← action.delay.mapM fun delay => return (⟨← compileBody model source delay.raw⟩ : Term)
    let arguments ← action.captures.mapM fun (_, value) =>
      return (⟨← compileBody model source value.raw⟩ : Term)
    compileSend model index target arguments delay
  else if stx.getKind == ``croSync || stx.getKind == ``croAsync || delayed then
    let (index, arguments) ← resolveCall model source.owner stx[if delayed then 2 else 1]
    let kind := if stx.getKind == ``croSync then CallKind.sync else CallKind.async
    let target := model.operations[index]!
    unless kind == target.signature.kind do
      throwErrorAt stx "sync requires a Request and async requires an Action (after also requires an Action)"
    modify fun lowering => { lowering with edges := lowering.edges.push (index, kind) }
    let arguments ← arguments.mapM fun arg => return (⟨← compileBody model source arg.raw⟩ : Term)
    match kind with
    | .sync =>
      let inputs := model.inputs.mapIdx (fun i _ => (⟨(localIdent "cro_input_" i).raw⟩ : Term))
      return (← `($(localIdent "cro_handler_" index) $inputs* $arguments*) : Term).raw
    | .async =>
      let delay ← if delayed then pure (some (⟨← compileBody model source stx[1]⟩ : Term))
        else pure none
      compileSend model index target arguments delay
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

private def compileModel (model : Compilation) (startup : Nat) (edges : Array Edges)
    (bindings : Array InputBinding) :
    CommandElabM Command := do
  let objects ← model.objects.mapM fun object => do
    let path := stringTerm object.declaration.path.toString
    let implementation := stringTerm object.declaration.implementation.toString
    let mut links := #[]
    for (name, arg) in object.arguments do
      if let .reference index := arg then
        links := links.push (← `(($(stringTerm name.toString),
          $(stringTerm model.objects[index]!.declaration.path.toString))))
    `((⟨$path, $implementation, [$links,*]⟩ : CRO.ObjectInfo))
  let mut methods := #[]
  let mut calls := #[]
  for index in [:model.operations.size] do
    let operation := model.operations[index]!
    let entry ← methodTerm model operation
    let kind ← if operation.signature.kind == .sync then `(CRO.CallKind.sync)
      else `(CRO.CallKind.async)
    let stateful ← if model.objects[operation.owner]!.declaration.template.fields.isEmpty then
      `(false) else `(true)
    methods := methods.push (← `((⟨$entry, $kind, $stateful⟩ : CRO.MethodInfo)))
    for (target, kind) in edges[index]!.toList.eraseDups do
      let destination ← methodTerm model model.operations[target]!
      let mode ← if kind == .sync then `(CRO.CallKind.sync) else `(CRO.CallKind.async)
      calls := calls.push (← `((⟨$entry, $destination, $mode⟩ : CRO.Call)))
  let entry ← methodTerm model model.operations[startup]!
  let inputs ← bindings.mapM fun binding => do
    let method ← methodTerm model model.operations[binding.operation]!
    `(($(stringTerm binding.port.getId.toString), $method))
  `(command| def $(mkIdent `model) : CRO.Model :=
    ⟨[$objects,*], [$methods,*], [$calls,*], $entry, [$inputs,*]⟩)

@[command_elab croSystem] private def elabSystem : CommandElab := fun declaration => do
  let `(command| system $name:ident $params:croBinder* where root :=
      $implementation:ident $arguments:ident* $ports:croInput*) := declaration
    | throwUnsupportedSyntax
  let inputs ← params.mapM parseBinder
  distinct (inputs.map Prod.fst)
  let env ← getEnv
  let known := interfaces.getState env
  let scope ← getCurrNamespace
  let declarations ← collectObjects (templates.getState env) known scope `root
    { name := mkIdent `root, implementation, arguments } none [] #[]
  addEditorInfo implementation.raw (templateKey declarations[0]!.implementation)
  let objects ← bindObjects known declarations inputs
  let mut operations := #[]
  for owner in [:objects.size] do
    let template := objects[owner]!.declaration.template
    let signatures ← parseInterface ((known.find? template.interfaceName).getD #[])
    for signature in signatures do
      let some handler := template.handlers.find? (fun handler =>
          handler.name.getId == signature.name.getId)
        | throwErrorAt name "internal error: missing operation '{signature.name.getId}'"
      operations := operations.push { owner, signature, handler }
  let model : Compilation := { objects, operations, inputs }
  let bindings ← ports.mapM (resolveInput model)
  distinct (bindings.map InputBinding.port ++
    #[mkIdent `initial, mkIdent `start, mkIdent `run, mkIdent `dispatch, mkIdent `model,
      mkIdent `Store, mkIdent `Message])
  let some startup := operations.findIdx? (fun operation =>
      operation.owner == 0 && operation.signature.name.getId == `run &&
      operation.signature.kind == .sync && operation.signature.arguments.isEmpty)
    | throwErrorAt implementation "the root needs a parameterless run request"
  let inputBinders ← (List.range inputs.size).toArray.mapM (inputBinder model)
  let inputTerms := inputs.mapIdx fun i _ => (⟨(localIdent "cro_input_" i).raw⟩ : Term)
  let mut bodies := #[]
  let mut edges := #[]
  let mut cursor := 0
  while cursor < operations.size do
    let operation := operations[cursor]!
    let expression ← `(doElem| $(operation.handler.body):term)
    let body ← `(do $expression:doElem)
    let (body, lowered) ← (compileBody model operation body.raw).run { operations }
    operations := lowered.operations
    bodies := bodies.push (⟨body⟩ : Term)
    edges := edges.push lowered.edges
    cursor := cursor + 1
  let model := { model with operations }
  let order ← orderOperations model edges
  let #[store, initial] ← compileStore model inputBinders
    | throwError "internal error: could not generate system storage"
  let mut commands := #[← `(command| namespace $name), store, ← compileMessages model, initial]
  for index in order do
    commands := commands ++ (← compileOperation model index bodies[index]! inputBinders inputTerms)
  commands := commands ++ (← compileScheduler model startup inputBinders inputTerms)
  commands := commands ++ (← compileInputs bindings inputBinders inputTerms)
  commands := commands.push (← compileModel model startup edges bindings)
  commands := commands.push (← `(command| end $name))
  elabCommand (mkNullNode (commands.map TSyntax.raw))

end CRO
