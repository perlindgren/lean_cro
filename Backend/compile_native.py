"""Compile the native subset of the elaborator's resolved backend export."""
from collections import Counter
import json
import re
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compile_program(program, values):
    require(program["version"] == 1, "unsupported backend export version")
    require(not program["ports"], "external input ports are not supported")
    require(program.get("idle") is None, "divergent idle bodies are not supported by the native backend")
    inputs = program["inputs"]
    require(all(item["type"] in ("Nat", "Int32", "Console") for item in inputs),
            "native inputs must be Nat, Int32, or Console")
    numeric_inputs = [i for i, item in enumerate(inputs) if item["type"] != "Console"]
    require(len(values) == len(numeric_inputs), "supply one value per numeric input")
    arguments = dict(zip(numeric_inputs, values))
    for i, value in arguments.items():
        if inputs[i]["type"] == "Nat":
            require(0 <= value < 2**64, "Nat inputs must fit in uint64_t")
        else:
            require(-(2**31) <= value < 2**31, "Int32 input out of range")
    fields = {}
    for obj in program["objects"]:
        require(not any(argument.get("projections") for argument in obj["arguments"]),
                "constructor field projections are not supported by the native backend")
        require(not any("constant" in argument for argument in obj["arguments"]),
                "named constant constructor arguments are not supported by the native backend")
        for field in obj["fields"]:
            name = obj["path"].replace(".", "__") + "__" + field["name"]
            require(field["type"] == "Int32" and re.fullmatch(r"-?\d+", field["initial"]),
                    f"unsupported state field {name}: expected an Int32 literal initializer")
            fields[name] = (f"state_{len(fields)}", int(field["initial"]) % 2**32)

    operations = program["operations"]
    require(all(len(op["arguments"]) <= 1 and
                all(arg["type"] == "Int32" for arg in op["arguments"]) and
                op["result"] in ("Unit", "Int32") for op in operations),
            "native handlers accept at most one Int32 argument and return Unit or Int32")

    def statement_lines(op):
        lines = [line.strip().replace("✝", "") for line in op["lowered"].splitlines()
                 if line.strip() != "do"]
        numeric = {item["name"]: arguments[item["input"]]
                   for item in program["objects"][op["owner"]]["arguments"]
                   if item.get("input") in arguments}
        int32_inputs = {item["name"] for item in program["objects"][op["owner"]]["arguments"]
                        if item.get("input") in arguments and inputs[item["input"]]["type"] == "Int32"}
        parameters = {arg["name"] for arg in op["arguments"]}
        actual_edges = Counter()

        def atom(value):
            if value in parameters:
                return "payload"
            if value in int32_inputs:
                return f"UINT32_C({numeric[value] % 2**32})"
            if re.fullmatch(r"-?\d+", value):
                return f"UINT32_C({int(value) % 2**32})"
            raise ValueError(f"{op['name']}: unsupported Int32 expression {value}")

        def argument(target, value):
            require(bool(value) == bool(operations[int(target)]["arguments"]),
                    "wrong number of native handler arguments")
            return atom(value) if value else "0"
        position = 0
        while position < len(lines):
            line = lines[position]
            position += 1
            if line.startswith("let _ ← CRO.enqueueTicket "):
                # The native subset can enqueue without materializing a cancellation ticket.
                line = line.replace("CRO.enqueueTicket ", "CRO.enqueue ", 1)
            if update := re.fullmatch(r"let nextValue ← pure \(\(← CRO.readField Store\.(\w+)\) ([+-]) (\w+)\)", line):
                field, sign, amount = update.groups()
                require(position < len(lines) and lines[position] ==
                        f"CRO.updateStore (fun store => {{ store with {field} := nextValue }})",
                        "unsupported state update")
                position += 1
                yield f"{fields[field][0]} {sign}= {atom(amount)};"
            elif value := re.fullmatch(r"pure \(← CRO.readField Store\.(\w+)\)", line):
                yield f"return {fields[value[1]][0]};"
            elif line == "pure ()":
                continue
            elif call := re.fullmatch(r"cro_handler_(\d+)(?: cro_input_\d+)*(?: (-?\w+))?", line):
                actual_edges[int(call[1]), False] += 1
                yield f"handler_{call[1]}({argument(call[1], call[2])});"
            elif send := re.fullmatch(
                r'(?:let _ ← )?CRO\.(enqueue|schedule) (?:(?:\(seconds (\d+)\)) )?'
                r'\(⟨"[^"]+", "[^"]+"⟩ : CRO.Method\) \(Message.action_(\d+)(?: (-?\w+))?\)', line
            ):
                kind, delay, target, payload = send.groups()
                require((kind == "schedule") == (delay is not None), "unsupported release expression")
                delay_us = int(delay or 0) * 1000000
                require(delay_us < 2**63 and operations[int(target)]["action"], "invalid native send")
                actual_edges[int(target), True] += 1
                yield f"post(handler_{target}, UINT64_C({delay_us}), {argument(target, payload)});"
            elif log := re.fullmatch(r'env\.println ("(?:[^"\\]|\\.)*")', line):
                yield f"puts({json.dumps(json.loads(log[1]))});"
            elif log := re.fullmatch(
                r'env\.println s! "([a-zA-Z ]+) \{(\w+)\}: count = '
                r'\{\(← CRO.readField Store\.(\w+)\)\}"', line
            ):
                prefix, binder, field = log.groups()
                require(binder in numeric and binder not in int32_inputs,
                        f"expected a Nat input for log identifier {binder}")
                yield (f'printf("{prefix} %" PRIu64 ": count = %" PRId64 "\\n", '
                       f'UINT64_C({numeric[binder]}), signed_count({fields[field][0]}));')
            else:
                raise ValueError(f"{op['name']}: unsupported native operation: {line}")
        expected_edges = Counter((edge["target"], edge["async"]) for edge in op["edges"])
        require(actual_edges == expected_edges, f"{op['name']}: native calls differ from elaborated edges")

    for variable, initial in fields.values():
        print(f"static uint32_t {variable} = UINT32_C({initial});")
    for i, op in enumerate(operations):
        print(f"{'uint32_t' if op['result'] == 'Int32' else 'void'} handler_{i}(uint32_t);")
    for i, op in enumerate(operations):
        print(f"{'uint32_t' if op['result'] == 'Int32' else 'void'} handler_{i}(uint32_t payload) {{")
        print("    (void)payload;")
        for statement in statement_lines(op):
            print("    " + statement)
        print("}")
    print(f"static void startup(void) {{ handler_{program['startup']}(0); }}")


if __name__ == "__main__":
    try:
        values = [int(value) for value in sys.argv[1:]]
        compile_program(json.load(sys.stdin), values)
    except (ValueError, KeyError) as error:
        sys.exit(f"native backend: {error}")
