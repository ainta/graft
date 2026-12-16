"""Measure small batches from distinct keys with the public GRAFT-160 guest pair."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
V3 = HERE.parents[1] / "v3"
sys.path.insert(0, str(V3 / "vm"))
from replay import check_claims


def run(pilot, j, n, trial, tmp):
    # Pin the guest text and the exact key/message pairs from the archived study.
    ref = V3 / "result"
    guest = (pilot / "guests" / f"gp5_{j}.py").read_bytes()
    prior = json.loads((ref / "vm-distinct-a" / f"n16_p{j}.json").read_text())
    assert hashlib.sha256(guest).hexdigest() == prior["guest_hash"]
    source = ref / "distinct" / f"p{j}.raw"
    width = {0: 6772, 68: 3981}[j]
    raw = source.read_bytes()
    assert len({raw[i:i + 40] for i in range(0, len(raw), width + 80)}) == 16
    env = dict(os.environ, GRAFT_ID=str(j), RAYON_NUM_THREADS="4")
    for k in ("MATCHED_SAVE", "MATCHED_BATCH"):
        env.pop(k, None)
    path = tmp / f"n{n}_p{j}_{trial}"
    binary = pilot / "target" / "release"
    result = subprocess.run(
        [binary / "leanvm-bench", "--prover", "experimental", "aggregate",
         "--sphincs", str(n), "--log-inv-rate", "1", "--repeat", "3", "--threads", "4"],
        cwd=pilot, check=True, capture_output=True, text=True,
        env=dict(env, MATCHED_BATCH=str(source), MATCHED_SAVE=str(path)))
    line = next(x for x in (result.stdout + "\n" + result.stderr).splitlines()
                if x.startswith("matched:"))
    assert "binding=ok" in line
    fields = dict(re.findall(r"(\w+)=([0-9.]+)", line))
    assert int(fields["n"]) == n
    check_claims(raw, path.with_suffix(".claims").read_bytes(), n, width)
    assert path.with_suffix(".proof").stat().st_size == int(fields["proof"])
    subprocess.run([binary / "check-proof", path], cwd=pilot, env=env, check=True,
                   stdout=subprocess.DEVNULL)
    return dict(id=j, keys=n, trial=trial, workers=4, repetitions=3,
                cycles=fields["cycles"], keccak_rows=fields["keccak"],
                proof_bytes=fields["proof"], peak_rss_bytes=fields["peak"],
                prove_s=fields["prove_s"], verify_s=fields["verify_s"])


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--pilot", type=Path, default=V3 / "work/pilot")
    opts = args.parse_args()
    writer = None
    with tempfile.TemporaryDirectory() as tmp:
        for n in (1, 4):
            for trial, order in enumerate(((0, 68), (68, 0), (0, 68)), start=1):
                for j in order:
                    row = run(opts.pilot.resolve(), j, n, trial, Path(tmp))
                    if writer is None:
                        writer = csv.DictWriter(sys.stdout, list(row), lineterminator="\n")
                        writer.writeheader()
                    writer.writerow(row)
                    sys.stdout.flush()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
