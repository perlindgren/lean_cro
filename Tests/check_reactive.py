"""Check static DSL errors. Run from the repository root after lake build."""
import subprocess
import tempfile
from pathlib import Path

cases = {
    "wrong action payload type": (
        'reactive Bad : Startup where\n'
        '  a := LinkedAmountCounter b\n'
        '  b := LinkedAmountCounter a\n'
        '  run : Request Unit := do async a.tick "wrong"\n',
        "mismatch",
    ),
    "wrong request argument type": (
        'reactive Bad : Startup where\n'
        '  a := LinkedAmountCounter b\n'
        '  b := LinkedAmountCounter a\n'
        '  run : Request Unit := do sync a.increase "wrong"\n',
        "mismatch",
    ),
    "missing constructor argument": (
        "reactive Bad : Startup where\n"
        "  a := LinkedAmountCounter\n"
        "  run : Request Unit := pure ()\n",
        "expected 1 constructor arguments",
    ),
    "extra constructor argument": (
        "reactive Bad : Startup where\n"
        "  a := LinkedAmountCounter a a\n"
        "  run : Request Unit := pure ()\n",
        "expected 1 constructor arguments",
    ),
    "undeclared reference": (
        "reactive Bad : Startup where\n"
        "  run : Request Unit := do sync friend.decrease 1\n",
        "unknown reactive receiver",
    ),
    "synchronous cycle": (
        "reactive Bad : Startup where\n"
        "  run : Request Unit := do sync self.run\n",
        "synchronous call cycle",
    ),
    "unknown constructor reference": (
        "reactive Bad : Startup where\n"
        "  a := LinkedAmountCounter missing\n"
        "  run : Request Unit := pure ()\n",
        "unknown constructor argument",
    ),
    "unknown message": (
        "reactive Bad : Startup where\n"
        "  a := LinkedAmountCounter a\n"
        "  run : Request Unit := do async a.missing\n",
        "unknown operation",
    ),
    "queuing a request": (
        "reactive Bad : Startup where\n"
        "  a := LinkedAmountCounter a\n"
        "  run : Request Unit := do async a.increase 1\n",
        "async requires an action",
    ),
    "implicit local capture": (
        "reactive Bad : Startup where\n"
        "  run : Request Unit := do\n"
        "    let localValue : Nat := 7\n"
        "    async Action do\n"
        "      let _ : Nat := localValue\n"
        "      pure ()\n",
        "unknown identifier `localvalue`",
    ),
    "wrong inline action capture type": (
        "reactive Bad : Startup where\n"
        "  run : Request Unit := do\n"
        '    async Action (payload : Nat := "wrong") do\n'
        "      let _ : Nat := payload\n"
        "      pure ()\n",
        "mismatch",
    ),
    "missing interface operation": (
        "reactive Bad : Startup where\n"
        "  count : Int := 0\n",
        "implementation is missing operation",
    ),
    "non-operation interface field": (
        "structure Invalid where\n"
        "  run : Request Unit\n"
        "  number : Nat\n"
        "reactive Bad : Invalid where\n"
        "  run : Request Unit := pure ()\n",
        "must be a request, an action, or idle",
    ),
    "operation outside the reference interface": (
        "structure Extended extends Startup where\n"
        "  reset : Request Unit\n"
        "reactive ExtendedRoot : Extended where\n"
        "  run : Request Unit := pure ()\n"
        "  reset : Request Unit := pure ()\n"
        "reactive Caller (target : Ref Startup) : Startup where\n"
        "  run : Request Unit := do sync target.reset\n"
        "reactive Bad : Startup where\n"
        "  target := ExtendedRoot\n"
        "  caller := Caller target\n"
        "  run : Request Unit := do sync caller.run\n",
        "unknown operation 'reset' on 'target'",
    ),
    "recursive object instantiation": (
        "reactive Bad : Startup where\n"
        "  child := Bad\n"
        "  run : Request Unit := pure ()\n",
        "recursive object instantiation",
    ),
}

for name, (body, expected) in cases.items():
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / "Check.lean"
        source.write_text(
            "import Examples.AmountCounter\nopen CRO\n"
            + body
            + "system BadSystem where\n  root := Bad\n"
        )
        result = subprocess.run(
            ["lake", "env", "lean", str(source)], capture_output=True, text=True
        )
        output = result.stdout + result.stderr
        if result.returncode == 0 or expected not in output.lower():
            raise AssertionError(f"{name}: unexpected compiler result\n{output}")
        print(f"{name}: correctly rejected")
