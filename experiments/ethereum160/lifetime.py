"""Shared coverage diagnostic for the five fixed profiles. No security theorem is inferred."""
import csv
import json
from math import log2
from pathlib import Path
import sys

V3 = Path(__file__).resolve().parents[2] / "v3"
sys.path.insert(0, str(V3 / "src"))
from exact import bounds
from audit import grouped
from coverage import local_table, nwords, up
from moments import first_sequence, law, sequence, transfer

S = 1 << 512
USERS = 40
MULTIPLES = (1, 2, 4, 10)
J = 13
MAX_PAIR_VISITS = 120


def fors(order, last):
    # Probability that every selected FORS value has appeared. In the second
    # moment the two targets in a tree may coincide, with probability 1/t.
    t = 1024
    for s in range(last + 1):
        d = t**s
        a = d - (t-1)**s
        if order == 2:
            distinct = d - 2*(t-1)**s + (t-2)**s
            a, d = a + (t-1)*distinct, t*d
        yield up(S * a**17, d**17)


def graft(p, last):
    # Compute *all* single-target rows through last, even for large visit counts.
    c, e, length, pos = tuple(p["c"]), p["e"], p["L"], tuple(p["pos"])
    owners, layers = 1 << p["u"], p["r"]
    n = nwords(c, e)
    table = local_table(c, e, length, pos, last, grouped)
    rows = transfer(c, e, length, pos, table, J)
    f = [0]
    for s in range(1, last + 1):
        f.append(list(first_sequence(s, 1 << length, n, table, owners, layers, S))[-1])
    assert f[1] == up(S, owners * ((1 << length) * n)**layers)
    g = [0]
    for s in range(1, min(last, MAX_PAIR_VISITS) + 1):
        z = list(sequence(s, length, n, table, rows, J, owners, layers, S))[-1]
        # For a fraction in [0,1] its second moment is also at most its mean.
        g.append(min(z, f[s]))
    return f, g


def run(name, quota, height, threshold, graph=None):
    # Each probability term is rounded upwards. The residual binomial tail is
    # included with coverage 1. Visits beyond g use the first-moment high part.
    laws = [law(height, quota * k, S, 250) for k in MULTIPLES]
    last = max(len(p) - 1 for p, _ in laws)
    if graph is None:
        f, g = list(fors(1, last)), list(fors(2, last))
    else:
        f, g = graft(graph, last)
    assert 0 < threshold <= 1 << 256
    for k, (p, tail) in zip(MULTIPLES, laws):
        _, _, multi, stop, union, one = bounds(
            f[:len(p)], g[:len(p)], p, tail, height, USERS, S)
        assert one > 0 and one <= multi <= union and union == one << USERS
        # Both profiles include the probability that a raw challenge passes
        # the digest filter (GRAFT) or selects a retained subtree (leanSPHINCS).
        den = S*S*(1 << 256)
        bits = lambda z: f"{log2(den)-log2(z*threshold):.3f}"
        yield [name, k, k*quota, height, len(p)-1, stop, bits(one), bits(multi)]


def main():
    output = csv.writer(sys.stdout, lineterminator="\n")
    output.writerow(["profile", "multiple", "requests", "index_bits", "tail_last",
                     "split", "mean_coverage_bits", "max_coverage_bound_bits_2pow40"])
    for label, h, ids, source in [("Standard", 20, (77, 72), "wallet"),
                                  ("Automated", 30, (68,), "parameters")]:
        rows = json.loads((V3 / "result" / (source+".json")).read_text())["profiles"]
        row = next(r for r in rows if r["id"] == ids[0])
        c = row["certificate"]
        quota = c["requests"]
        output.writerows(run("leanSPHINCS "+label, quota, h, 1 << (256+h-30)))
        sys.stdout.flush()
        for ident in ids:
            instance = next(r for r in rows if r["id"] == ident)
            cert = instance["certificate"]
            assert cert["requests"] == quota
            output.writerows(run("GRAFT "+instance["name"], quota, cert["params"]["h"],
                                 int(cert["message_limit"], 16), cert["params"]))
            sys.stdout.flush()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
