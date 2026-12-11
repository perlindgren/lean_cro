"""Generate system documentation from the elaborator's exported IR."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


def label(value):
    """Keep source expressions inside a single Mermaid label."""
    text = " ".join(value.split())
    return "".join(f"#{ord(char)};" if char in '#"<>&|`' else char for char in text)


def diagrams(program, ceilings):
    objects = program["objects"]
    operations = program["operations"]
    structure = ["flowchart TD"]
    for index, obj in enumerate(objects):
        name = f'{obj["path"]} · {obj["implementation"]}'
        if obj["path"] in ceilings:
            name += f' · SRP ceiling {ceilings[obj["path"]]}'
        structure.append(f'  o{index}["{label(name)}"]')
        if obj["parent"] is not None:
            structure.append(f'  o{obj["parent"]} -->|"contains"| o{index}')
        for argument in obj["arguments"]:
            if "object" in argument:
                structure.append(f'  o{index} -. "{label(argument["name"])} (Ref)" .-> o{argument["object"]}')

    interactions = ["flowchart TD", '  startup["Startup"]']
    for index, operation in enumerate(operations):
        path = objects[operation["owner"]]["path"]
        interactions.append(f'  m{index}["{label(path + "." + operation["name"])}"]')
    interactions.append(f'  startup --> m{program["startup"]}')
    if (idle := program.get("idle")) is not None:
        interactions.append(f'  idle["Runtime idle"] --> m{idle}')
    for index, port in enumerate(program["ports"]):
        interactions.append(f'  p{index}["{label(port["name"])}"] --> m{port["operation"]}')
    for index, operation in enumerate(operations):
        for edge in operation["edges"]:
            target = edge["target"]
            if edge["async"]:
                delay = edge["delay"] or "0"
                deadline = edge["deadline"]
                timing = f"async · after {delay} · "
                timing += f"before {deadline}" if deadline is not None else "infinite deadline"
                interactions.append(f'  m{index} -. "{label(timing)}" .-> m{target}')
            else:
                interactions.append(f'  m{index} -->|"sync"| m{target}')
    return [("Object structure", structure), ("Message interactions", interactions)]


def run(*args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("system")
    parser.add_argument("--output", type=Path, default=Path(".lake/build/system-docs"))
    parser.add_argument("--markdown-only", action="store_true")
    args = parser.parse_args()
    for name in (args.module, args.system):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", name):
            parser.error(f"invalid Lean name: {name}")

    run("lake", "build", args.module)
    backend_ir, ceilings = json.loads(run(
        "lake", "env", "lean", "--stdin",
        input=(
            f"import {args.module}\n"
            f"#eval IO.println (Lean.toJson ({args.system}.backendIR, {args.system}.srp.ceilings)).compress\n"
        ),
        stdout=subprocess.PIPE,
    ).stdout)
    args.output.mkdir(parents=True, exist_ok=True)
    sections = []
    for title, lines in diagrams(json.loads(backend_ir), dict(ceilings)):
        graph = "\n".join(["---", f"title: {args.system.rsplit('.', 1)[-1]} — {title}", "---", *lines])
        sections.append((title, graph))
    markdown = args.output / f"{args.system}.md"
    markdown.write_text(
        f"# {args.system}\n\n" + "\n".join(
            f"## {title}\n\n```mermaid\n{graph}\n```\n" for title, graph in sections
        ), encoding="utf-8"
    )
    print(markdown, flush=True)
    if args.markdown_only:
        return

    dependencies = {
        "merman-cli": "cargo install merman-cli --version 0.12.3 --locked",
        "pdfunite": (
            "install Poppler utilities (Debian/Ubuntu: sudo apt install poppler-utils, "
            "Arch Linux: sudo pacman -S poppler, macOS: brew install poppler)"
        ),
    }
    missing = [f"  {command}: {install}" for command, install in dependencies.items()
               if not shutil.which(command)]
    if missing:
        parser.exit(2, "\n".join([
            "PDF export requires these commands on PATH:",
            *missing,
            "Use --markdown-only to generate Markdown without PDF tools.",
            "",
        ]))

    pdf = args.output / f"{args.system}.pdf"
    with TemporaryDirectory(dir=args.output) as directory:
        work = Path(directory)
        pages = []
        for index, (_, graph) in enumerate(sections):
            source = work / f"{index}.mmd"
            page = work / f"{index}.pdf"
            source.write_text(graph, encoding="utf-8")
            run("merman-cli", "render", str(source), "--format", "pdf", "--output", str(page))
            pages.append(str(page))
        merged = work / "system.pdf"
        run("pdfunite", *pages, str(merged))
        merged.replace(pdf)
    print(pdf)


if __name__ == "__main__":
    try:
        main()
    except (subprocess.CalledProcessError, FileNotFoundError) as error:
        raise SystemExit(f"System documentation generation failed: {error}") from error
