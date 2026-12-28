"""List every public theorem in MRCN/ and check the axioms that each one uses.

Run from the root of the repository, after `lake build`:
    python3 scripts/audit.py             check Audit.lean and write verification/axioms.txt
    python3 scripts/audit.py --write     rebuild Audit.lean after adding theorems
    python3 scripts/audit.py --jobs 1    use one Lean process instead of three
"""
from pathlib import Path
import argparse
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|run_tac|run_cmd)\b")
REPORT = re.compile(r"'([^ \n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")

parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("--write", action="store_true")
parser.add_argument("--jobs", type=int, default=3)
options = parser.parse_args()

# Collect the full names. Private theorems are covered through the public ones that use them.
names = []
sources = sorted(Path("MRCN").glob("*.lean"))
for path in sources:
    text = path.read_text(encoding="utf-8")
    if FORBIDDEN.search(text):
        sys.exit(f"forbidden word in {path}: {FORBIDDEN.search(text)[0]}")
    prefix = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            prefix.append(line.split()[1])
        if line.startswith("end ") and prefix:
            prefix.pop()
        line = re.sub(r"^(?:@\[[^]]+\]\s+)*", "", line.strip())
        if line.startswith(("theorem ", "lemma ")):
            names.append(".".join([*prefix, line.split()[1]]))
if not names or len(names) != len(set(names)):
    sys.exit("no theorems found, or a name occurs twice")
names.sort()
audit = "import MRCN\n\n" + "".join(f"#print axioms {name}\n" for name in names)

if options.write:
    Path("Audit.lean").write_text(audit, encoding="utf-8")
    print(f"wrote Audit.lean with {len(names)} theorems")
    sys.exit(0)
if Path("Audit.lean").read_text(encoding="utf-8") != audit:
    sys.exit("Audit.lean is out of date. Run this script with --write.")

# The root module must import every module, so that `lake build` checks all of them.
imports = {path.stem: set(re.findall(r"^import MRCN\.(\w+)", path.read_text(encoding="utf-8"), re.M)) for path in sources}
reached, todo = set(), re.findall(r"^import MRCN\.(\w+)", Path("MRCN.lean").read_text(encoding="utf-8"), re.M)
while todo:
    module = todo.pop()
    if module not in reached:
        reached.add(module)
        todo.extend(imports[module])
if reached != set(imports):
    sys.exit(f"not imported by MRCN.lean: {sorted(set(imports) - reached)}")

# Ask Lean, in several processes at a time.
size = -(-len(names) // max(1, options.jobs))
with tempfile.TemporaryDirectory() as folder:
    running = []
    for start in range(0, len(names), size):
        part = Path(folder) / f"Part{start}.lean"
        part.write_text("import MRCN\n" + "".join(f"#print axioms {n}\n" for n in names[start:start + size]), encoding="utf-8")
        output = open(part.with_suffix(".out"), "w+", encoding="utf-8")
        running.append((subprocess.Popen(["lake", "env", "lean", str(part)], stdout=output, stderr=subprocess.STDOUT), output))
    report, failed = "", False
    for process, output in running:
        failed |= process.wait() != 0
        output.seek(0)
        report += output.read()
        output.close()
if failed:
    sys.exit(report[-3000:])

seen = set()
for name, used in REPORT.findall(report):
    extra = {item.strip() for item in used.split(",") if item.strip()} - ALLOWED
    if extra:
        sys.exit(f"{name} uses {sorted(extra)}")
    seen.add(name)
if seen != set(names):
    sys.exit(f"no report for {sorted(set(names) - seen)}")
Path("verification").mkdir(exist_ok=True)
Path("verification/axioms.txt").write_text(report, encoding="utf-8")
print(f"{len(sources)} modules, {len(names)} public theorems.")
print("Axioms used: at most " + ", ".join(sorted(ALLOWED)) + ".")
