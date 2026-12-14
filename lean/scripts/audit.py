"""Check the public theorem list and the kernel dependencies of every result."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
expected = {
    f"Graft.Wire.{name}"
    for p in ("short143", "steady", "v1")
    for name in (f"single_{p}", *(f"many_{p}_{k}" for k in (10, 20, 30, 40)),
                 f"all_{p}", f"correct_{p}", f"sizes_{p}")
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
run = subprocess.run(["lake", "env", "lean", "-j1", "Audit.lean"],
                     cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(run.stdout, end="")
run.check_returncode()
results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", run.stdout, re.M)
if len(results) != len(expected) or {n for n, _ in results} != expected:
    raise SystemExit("The theorem list differs from the expected 24 names.")
for name, axioms in results:
    if {x.strip() for x in axioms.split(",")} != allowed:
        raise SystemExit(f"Unexpected axiom list for {name}: {axioms}")
print(f"{len(expected)} results checked. Only propext, Classical.choice and Quot.sound occur.")
