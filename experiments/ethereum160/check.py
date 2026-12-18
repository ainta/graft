"""Verify the public CSVs, frame signatures, claim bindings and timing summaries.

Use revm/run.sh to re-execute bytecode, and leanvm/replay.sh to check the
serialized proofs with the two guest programs.
"""
from collections import defaultdict
import csv
from hashlib import sha256
from pathlib import Path
from statistics import median
import sys

from revm.fresh import APPROVAL, LIMITS, T, V3, costs, rlp, signed_tx
from leanvm.measure import check_claims, WIDTH

HERE = Path(__file__).resolve().parent
D = HERE / "results"
ARCHIVE = V3 / "result"


def rows(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def unique(table, *keys):
    indexed = {tuple(int(r[k]) for k in keys): r for r in table}
    assert len(indexed) == len(table)
    return indexed


def gas():
    same = 0
    archived = rows(D / "replay.csv")
    reference = {(int(r["id"]), int(r["i"])): r
                 for path in (ARCHIVE / "evm").glob("p*.csv") for r in rows(path)}
    revised = rows(D / "fresh.csv")
    assert len(archived) == 252 and len(revised) == 80
    for table in (archived, revised):
        for r in table:
            assert r["revm_cancun"] == r["revm_osaka"] == r["revm_amsterdam"]
    old = unique(archived, "id", "key_index", "sample")
    for (j, key, i), r in old.items():
        if key:
            assert not r["py_evm_cancun"]
            continue
        before = reference[j, i]
        assert r["revm_cancun"] == before["pure_exec"] == r["py_evm_cancun"]
        assert r["bytes"] == before["sig_bytes"]
        same += 1
    assert same == len(reference) == 192
    assert 2 * min(int(r["revm_cancun"]) for r in archived + revised) > 100000
    assert len({(r["id"], r["key_index"]) for r in archived}) == 72
    print("Original frames:", len(archived), "records,", same, "identical py-evm costs")
    budgets = unique(rows(D / "budgets.csv"), "id", "sample")
    reports = unique(revised, "id", "sample")
    assert len(budgets) == len(reports) == 16 * len(LIMITS)
    print("id  median gas   max gas   cold+max   proof limit   prefix   floor")
    for j, limit in LIMITS.items():
        raw = (D / f"frames/p{j}-k0.raw").read_bytes()
        width = 80 + int(reference[j, 0]["sig_bytes"])
        assert len(raw) == 16 * width
        used = []
        floors = set()
        for i in range(16):
            row = reports[j, i]
            assert int(row["key_index"]) == 0 and int(row["bytes"]) == width - 80
            used.append(int(row["revm_cancun"]))
            b = raw[i * width:(i + 1) * width]
            pk, msg, sig = b[:40], b[40:80], b[80:]
            assert pk == (ARCHIVE / f"test-a/p{j}.pk").read_bytes()
            tx = signed_tx(j, i, pk, msg, sig)
            if i == 0:
                assert (D / f"frames/p{j}.rlp").read_bytes() == T + rlp.encode(tx)
            terms = costs(tx)
            floors.add(terms["floor"])
            computed = dict(id=j, sample=i, proof_limit=limit, wallet_limit=APPROVAL, **terms)
            assert computed == {k: int(v) for k, v in budgets[j, i].items()}
            assert terms["max_gas"] == terms["floor"] and terms["state_limit"] == 0
            assert terms["floor"] == 12000 + 64 * sum(len(rlp.encode(frame)) for frame in tx[4])
        assert len(floors) == 1
        assert max(used) + 3000 <= limit <= 100000 - APPROVAL
        print(f"{j:2}  {median(used):10.1f}  {max(used):8}  {max(used)+3000:9}  "
              f"{limit:12}  {limit+APPROVAL:7}  {floors.pop():6}")


def vm():
    data = rows(D / "official160.csv")
    assert len(data) == 4 * 3 * 3
    summary = defaultdict(list)
    per_guest = defaultdict(set)
    for r in data:
        assert r["workers"] == "4" and r["repetitions"] == "3"
        j, n = int(r["id"]), int(r["keys"])
        summary[j, n].append(r)
        per_guest[j].add(r["guest_sha256"])
    assert all(len(v) == 1 for v in per_guest.values())
    assert per_guest[0] == per_guest[1]
    print("id  keys   cycles/key   rows/key  proof B    MiB   prove s")
    for j in WIDTH:
        raw = (ARCHIVE / f"distinct/p{j}.raw").read_bytes()
        for n in (1, 4, 16):
            group = summary[j, n]
            assert sorted(int(r["trial"]) for r in group) == [1, 2, 3]
            for col in ("cycles", "keccak_rows", "proof_bytes", "cells", "committed", "claims_sha256"):
                assert len({r[col] for r in group}) == 1
            h = group[0]
            if n == 16:
                stem = D / f"proofs/n16_p{j}_1"
                claims = stem.with_suffix(".claims").read_bytes()
                assert sha256(claims).hexdigest() == h["claims_sha256"]
                assert stem.with_suffix(".proof").stat().st_size == int(h["proof_bytes"])
                check_claims(raw, claims, n, WIDTH[j])
            rss = median(int(r["peak_rss_bytes"]) for r in group) / 2**20
            seconds = median(float(r["prove_s"]) for r in group)
            print(f"{j:2}  {n:4}  {int(h['cycles'])/n:11.2f}  "
                  f"{int(h['keccak_rows'])/n:9.2f}  {int(h['proof_bytes']):7}  "
                  f"{rss:6.1f}  {seconds:8.3f}")


def wallet():
    usage = unique(rows(D / "wallet.csv"), "id", "message_index", "paired_arm_sha3")
    assert len(usage) == 18
    print("id  paired  wall ms  CPU ms  max process MiB")
    for j in (1, 72, 77):
        log = (ARCHIVE / f"test-a/p{j}.log").read_text().splitlines()
        for mode in (1, 0):
            group = [usage[j, i, mode] for i in range(3)]
            for i, r in enumerate(group):
                assert log[0].split()[3] == r["keygen_permutations"]
                assert log[i+1].split()[4] == r["sign_permutations"]
                assert int(r["peak_rss_bytes"]) >= int(r["start_peak_rss_bytes"])
            w = median(float(r["wall_ms"]) for r in group)
            cpu = median(float(r["cpu_ms"]) for r in group)
            peak = max(int(r["peak_rss_bytes"]) for r in group) / 2**20
            print(f"{j:2}  {mode:6}  {w:7.1f}  {cpu:6.1f}  {peak:7.3f}")


def lifetime():
    series = defaultdict(list)
    for row in rows(D / "lifetime.csv"):
        series[row["profile"]].append(row)
    assert len(series) == 5
    for name, group in series.items():
        q = 130687 if name.endswith(("Standard", "Wallet", "Wallet-Core")) else 33981680
        assert [int(r["requests"]) for r in group] == [q, 2*q, 4*q, 10*q]
        mean = [float(r["mean_coverage_bits"]) for r in group]
        maximum = [float(r["max_coverage_bound_bits_2pow40"]) for r in group]
        assert all(x - 40 <= y + 0.001 <= x + 0.001 for x, y in zip(mean, maximum))
        assert sorted(mean, reverse=True) == mean
        print(name, *mean)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    gas()
    vm()
    wallet()
    lifetime()
