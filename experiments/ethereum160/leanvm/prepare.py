"""Build a disposable leanVM benchmark tree for the 40-byte claim comparison.

The upstream leanSPHINCS program, hints and proof verifier remain intact.
Each run chooses either that program or one GP5 program before compilation.
"""
import argparse
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
VM = HERE.parents[2] / "v3" / "vm"
sys.path.insert(0, str(VM))
import guest
import layout

COMMIT = "114ddac89af0f329d947238fa72920d668d45f76"


def replace(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f"Expected exactly one occurrence of {old!r}")
    return src.replace(old, new)


class Program(guest.Program):
    """Map GRAFT's 19 + 21 public-key bytes to the host's two 20-byte fields."""

    def begin(self):
        super().begin()
        # The upstream statement commits to pk[20:] || pk[:20] || message.
        # The original guest reconstructs the last eight message bytes as zero.
        # Match this in the statement as well, instead of hinting any extra bytes.
        order = list(range(20, 40)) + list(range(20)) + list(range(40, 72))
        for i in range(5):
            tag = f"signer[GEN ** {i}] = "
            j, = [k for k, line in enumerate(self.body) if line.startswith(tag)]
            part = order[16 * i:16 * (i + 1)]
            self.body[j] = tag + guest.pack([guest.buf("octs", b) for b in part])

    def build(self):
        text = super().build().replace("out_two=1", "two=1")
        assert "def verify_lean_sphincs(" not in text and text.count("gwords = gp_init_words()") == 1
        assert text.count("verify_graft(lean_sphincs_table") == 1
        return text


def host():
    old = (VM / "graft.rs").read_text()
    start = old.index("use super::cells")
    prefix = old[start:old.index("pub(super) fn source()")]
    rest = old[old.index("struct Big("):]
    return prefix + (HERE / "transport.rs").read_text() + "\n" + rest


def prepare(upstream, dst):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(upstream), *args], text=True).strip()

    assert git("rev-parse", "HEAD") == COMMIT
    assert not git("status", "--porcelain", "--untracked-files=no")
    if dst.exists():
        raise SystemExit("Choose a new output directory.")
    dst.mkdir(parents=True)
    # Copy only tracked bytes. The prover, ISA, circuits and dependency lockfile
    # come unchanged from the fixed upstream tree.
    for filename in git("ls-files", "-z", "bench", "crates", "guests", "scripts",
                        ".cargo", "Cargo.toml", "Cargo.lock", "LICENSE-APACHE",
                        "LICENSE-MIT").split("\0"):
        if filename:
            target = dst / filename
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(upstream / filename, target)
    src = dst / "crates/aggregation/src"

    def edit(path, old, new):
        path.write_text(replace(path.read_text(), old, new))

    (src / "graft.rs").write_text(host())
    edit(src / "lib.rs", "mod hints;", "mod hints;\nmod graft;\npub use graft::fixture;")
    edit(src / "guest.rs", "parse_with_replacements(GUEST_SOURCE,",
         "parse_with_replacements(super::graft::source().unwrap_or(GUEST_SOURCE),")
    edit(src / "node.rs", "lean_sphincs_hints(pk, sig, message)",
         """if let Some(p) = super::graft::config() {
                    super::graft::hints(p, pk, sig, message)
                } else {
                    lean_sphincs_hints(pk, sig, message)
                }""")
    bench = dst / "bench/src/benchmark.rs"
    signer = "    signers_cache::get_lean_sphincs_signers::<P>(to)[from..to].to_vec()"
    edit(bench, signer, """    if let Ok(path) = std::env::var("MATCHED_BATCH") {
        return aggregation::fixture(&path, from, to);
    }
""" + signer)
    anchor = "    drop(trace_span);\n\n    let mut inputs = Vec::new();"
    edit(bench, anchor, "    drop(trace_span);\n" +
         (HERE / "report.rs").read_text() + "\n    let mut inputs = Vec::new();")
    (dst / "bench/src/bin").mkdir(exist_ok=True)
    verify = (VM / "check_proof.rs").read_text()
    verify = replace(verify, "for i in [35, 0]", "for i in [0, 31, 39]")
    verify = replace(verify, "Change a message byte or a public-key byte", "Change a message byte")
    (dst / "bench/src/bin/check-proof.rs").write_text(verify)

    guest.up = upstream
    profiles = [p for p in layout.profiles if p.id in (68, 77)]
    assert len(profiles) == 2
    (src / "graft_config.rs").write_text(
        "static CONFIGS: &[Config] = &[\n" +
        ",\n".join(layout.config(p) for p in profiles) + "\n];\n")
    for p in profiles:
        (dst / "guests" / f"gp5_{p.id}.py").write_text(Program(p).build())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("dst", type=Path)
    opts = parser.parse_args()
    prepare(opts.upstream.resolve(), opts.dst.resolve())
