"""Check native slot layouts and output against the Lean reference runners."""

from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(command, source=None):
    return subprocess.run(command, cwd=ROOT, input=source, text=True,
                          stdout=subprocess.PIPE, check=True).stdout


cases = [
    ("AfterInt32Example", "1 2", "simulate Console.capture 8", False),
    ("ArgI32Example", "1 2 -7", "simulate Console.capture (-7) 8", True),
]

with tempfile.TemporaryDirectory() as folder:
    export = Path(folder) / "system.json"
    for module, inputs, simulation, has_payload in cases:
        runner = ["lake", "env", "lean", "--stdin"]
        header = f"import Examples.{module}\nopen CRO {module}\n"
        native = run(["sh", "Backend/run-native", f"Examples.{module}",
                      f"{module}.Counters", inputs, "--ticks", "8"])
        reference = run(runner, header + f"""
#eval do
  for line in outputLines ({simulation}).trace do
    IO.println line
""")
        assert native == reference, (module, native, reference)

        export.write_text(run(runner, header + "#eval IO.println Counters.backendIR\n"))
        queue = run(["lake", "env", "lean", "--run", "Backend/Queue.lean", str(export)])
        assert "#define QUEUE_CAPACITY 1\n" in queue, (module, queue)
        assert ("    uint32_t payload;\n" in queue) == has_payload, (module, queue)
        print(f"{module}: native trace matches Lean and the inferred slot has the expected layout")
