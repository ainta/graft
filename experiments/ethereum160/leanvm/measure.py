"""Run both 160-bit guests with the same experimental prover, on distinct keys."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[2] / "v3/result/distinct"
WIDTH = {0: 6772, 1: 6772, 68: 3981, 77: 3819}


def check_claims(raw, claims, n, width):
    assert len(raw) == 16 * (80 + width)
    expected = [raw[j:j + 80] for j in range(0, n * (80 + width), 80 + width)]
    assert len({v[:40] for v in expected}) == n
    assert all(v[72:] == bytes(8) for v in expected)
    assert len(claims) == 17 + 80 * n
    assert claims[:8] == bytes(8) and claims[-1] == 0
    assert int.from_bytes(claims[8:16], "little") == n
    assert sorted(expected) == sorted(claims[j:j + 80] for j in range(16, len(claims) - 1, 80))


def run(opts, j, n, trial, folder):
    guest = opts.pilot / "guests" / ("lean_ethereum.py" if j < 2 else f"gp5_{j}.py")
    inputs = DATA / f"p{j}.raw"
    env = dict(os.environ, GRAFT_ID=str(j), RAYON_NUM_THREADS=str(opts.workers))
    for name in list(env):
        if name.startswith(("MATCHED_", "DBG_")):
            del env[name]
    path = folder / f"n{n}_p{j}_{trial}"
    proc = subprocess.run(
        [opts.bin / "leanvm-bench", "--prover", "experimental", "aggregate",
         "--sphincs", str(n), "--log-inv-rate", "1", "--repeat", str(opts.repeat),
         "--threads", str(opts.workers)],
        env=dict(env, MATCHED_BATCH=str(inputs), MATCHED_SAVE=str(path)),
        cwd=opts.pilot, text=True, capture_output=True,
    )
    if proc.returncode:
        sys.stderr.write(proc.stdout + proc.stderr)
        proc.check_returncode()
    line, = [s for s in (proc.stdout + "\n" + proc.stderr).splitlines() if s.startswith("matched:")]
    fields = dict(re.findall(r"(\w+)=([0-9.]+)", line))
    assert "binding=ok" in line and int(fields["n"]) == n
    claims = path.with_suffix(".claims").read_bytes()
    check_claims(inputs.read_bytes(), claims, n, WIDTH[j])
    assert path.with_suffix(".proof").stat().st_size == int(fields["proof"])
    subprocess.run([opts.bin / "check-proof", path], cwd=opts.pilot, env=env,
                   check=True, stdout=subprocess.DEVNULL)
    return dict(id=j, keys=n, trial=trial, workers=opts.workers, repetitions=opts.repeat,
                cycles=fields["cycles"], keccak_rows=fields["keccak"], cells=fields["memory"],
                committed=fields["committed"], bytecode=fields["code"],
                proof_bytes=fields["proof"], peak_rss_bytes=fields["peak"],
                prove_s=fields["prove_s"], verify_s=fields["verify_s"],
                guest_sha256=sha256(guest.read_bytes()).hexdigest(),
                claims_sha256=sha256(claims).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pilot", type=Path)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--profiles", type=int, nargs="+", default=[0, 68, 1, 77])
    parser.add_argument("--sizes", type=int, nargs="+", default=[1, 4, 16])
    parser.add_argument("--save", type=Path)
    opts = parser.parse_args()
    opts.pilot = opts.pilot.resolve()
    opts.bin = opts.bin.resolve() if opts.bin else opts.pilot / "target/release"
    assert all(1 <= n <= 16 for n in opts.sizes)
    assert opts.workers > 0 and opts.repeat > 0 and opts.trials > 0
    output = None
    with tempfile.TemporaryDirectory() as tmp:
        folder = opts.save.resolve() if opts.save else Path(tmp)
        if opts.save:
            folder.mkdir(parents=True, exist_ok=False)
        for n in opts.sizes:
            for trial in range(1, opts.trials + 1):
                ids = opts.profiles
                start = (trial - 1) % len(ids)
                for j in ids[start:] + ids[:start]:
                    row = run(opts, j, n, trial, folder)
                    if output is None:
                        output = csv.DictWriter(sys.stdout, list(row), lineterminator="\n")
                        output.writeheader()
                    output.writerow(row)
                    sys.stdout.flush()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    main()
