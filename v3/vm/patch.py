"""Build the matched benchmark tree from the pinned, untouched leanVM checkout."""
from pathlib import Path
import shutil
HERE=Path(__file__).resolve().parent
up=HERE.parent/'work/leanVM'
dst=HERE.parent/'work/pilot'
dst.mkdir(parents=True,exist_ok=True)
a='crates/aggregation/src/'
for path in ['Cargo.lock','Cargo.toml','bench','crates','guests','scripts','.cargo','LICENSE-APACHE','LICENSE-MIT']:
 if (dst/path).exists():continue
 if (up/path).is_dir():shutil.copytree(up/path,dst/path)
 else:shutil.copy(up/path,dst/path)
def edit(name,*pairs):
 s=(up/name).read_text()
 for loc,into in pairs:
  assert s.count(loc)==1,loc
  s=s.replace(loc,into)
 (dst/name).write_text(s)
edit(a+'lib.rs',('mod hints;', 'mod hints;\nmod graft;\npub use graft::fixture;'))
edit(a+'guest.rs',('let guest = compile(\n        &parse_with_replacements(GUEST_SOURCE,', '''let pinned = super::graft::source().unwrap_or(GUEST_SOURCE);
    let guest = compile(
        &parse_with_replacements(pinned,'''))
edit(a+'node.rs',('lean_sphincs_hints(pk, sig, message)','''if std::env::var_os("GRAFT_ID").is_some() {
                    super::graft::hints(pk, sig, message)
                } else {
                    lean_sphincs_hints(pk, sig, message)
                }'''))
edit('bench/src/benchmark.rs',
 ('    signers_cache::get_lean_sphincs_signers::<P>(to)[from..to].to_vec()',
 '''    if let Ok(path) = std::env::var("MATCHED_BATCH") {
        return aggregation::fixture(&path, from, to);
    }
    signers_cache::get_lean_sphincs_signers::<P>(to)[from..to].to_vec()'''),
 ('    drop(trace_span);\n\n    let mut inputs = Vec::new();',
 '''    drop(trace_span);
    if std::env::var_os("MATCHED_BATCH").is_some() {
        assert_eq!(claims.lean_sphincs.len(), n_lean_sphincs);
        let mut expected: Vec<_> = raw_lean_sphincs.iter().map(|v| (v.0,v.1)).collect();
        expected.sort_unstable();
        assert_eq!(claims.lean_sphincs, expected);
        let mut changed=claims.clone();
        changed.lean_sphincs[0].1[9] ^= 1;
        assert!(!sig.verify(&changed));
        changed=claims.clone();
        changed.lean_sphincs[0].1[3] ^= 1;
        assert!(!sig.verify(&changed));
        println!("matched: n={} prove_s={:.9} verify_s={:.9} proof={} cycles={} memory={} committed={} keccak={} peak={} code={} tables={:?} binding=ok",n_lean_sphincs,
            prove_time.mean(),verify_time.mean(),sig.to_bytes().len(),stats.cycles,stats.memory_used,stats.total_committed,stats.table_heights[5],bench_harness::peak_rss_bytes(),aggregation::unified_guest().code_len(),stats.table_heights);
        if let Ok(path) = std::env::var("MATCHED_SAVE") {
            std::fs::write(format!("{path}.proof"),sig.to_bytes()).unwrap();
            std::fs::write(format!("{path}.claims"),claims.to_bytes()).unwrap();
        }
    }

    let mut inputs = Vec::new();'''),
 ('&format!("\\naggregation, {}", inputs.join(", ")),','&format!("\\naggregation, {} / guest {}", inputs.join(", "), std::env::var("GRAFT_ID").unwrap_or_else(|_|"0".to_string())),'))
shutil.copyfile(HERE/'graft.rs',dst/a/'graft.rs')


# Extra binary for independent replay. No witness file is read by this command.
(dst/'bench/src/bin').mkdir(exist_ok=True)
shutil.copyfile(HERE/'check_proof.rs',dst/'bench/src/bin/check-proof.rs')

