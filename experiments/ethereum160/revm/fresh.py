"""Regenerate public three-frame fixtures. Runs offline with the test signer."""

import csv
from pathlib import Path
import subprocess
import sys

V3 = Path(__file__).resolve().parents[3] / "v3"
sys.path.insert(0, str(V3 / "evm"))
from frames import H, KEYZERO, PROFILE, T, Reference, compute, costs, rlp, sphincs, template

LIMITS = {1: 92000, 77: 63000, 72: 75000, 68: 64000, 0: 92000}
APPROVAL = 8000


def signed_tx(j, i, pk, msg, sig):
    tx = template(j, i, pk, len(sig), limit=LIMITS[j])
    tx[4][1][3][0] = APPROVAL
    tx[4][0][5] = H(pk) + KEYZERO + pk + sig
    assert compute(tx) + bytes(8) == msg
    assert sum(frame[3][0] for frame in tx[4][:2]) <= 100000
    assert (Reference(PROFILE[j], pk).verify(msg, sig)
            if j > 1 else sphincs.verify(pk, msg, sig))
    return tx


def generate(signer, dst):
    folder = dst / "frames"
    folder.mkdir()
    with (dst / "budgets.csv").open("w", newline="") as f:
        writer = None
        for j, proof in LIMITS.items():
            size = PROFILE[j].size if j > 1 else sphincs.SIG
            with (folder / f"p{j}-k0.raw").open("wb") as raw, subprocess.Popen(
                [str(signer), str(j), "1", "0"], stdin=subprocess.PIPE,
                stdout=subprocess.PIPE, text=True
            ) as proc:
                pk = bytes.fromhex(proc.stdout.readline())
                assert len(pk) == 40 and pk == (V3 / f"result/test-a/p{j}.pk").read_bytes()
                for i in range(16):
                    tx = template(j, i, pk, size, limit=proof)
                    tx[4][1][3][0] = APPROVAL
                    msg = compute(tx) + bytes(8)
                    print(msg.hex(), file=proc.stdin, flush=True)
                    sig = bytes.fromhex(proc.stdout.readline())
                    assert len(sig) == size
                    tx = signed_tx(j, i, pk, msg, sig)
                    if not i:
                        (folder / f"p{j}.rlp").write_bytes(T + rlp.encode(tx))
                    raw.write(pk + msg + sig)
                    row = dict(id=j, sample=i, proof_limit=proof, wallet_limit=APPROVAL, **costs(tx))
                    if writer is None:
                        writer = csv.DictWriter(f, list(row), lineterminator="\n")
                        writer.writeheader()
                    writer.writerow(row)
                proc.stdin.close()
                assert proc.wait() == 0
                f.flush()
                print(j, "16 signatures verified", row["floor"], flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    generate(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
