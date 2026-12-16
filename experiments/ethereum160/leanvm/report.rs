    if std::env::var_os("MATCHED_BATCH").is_some() {
        assert_eq!(claims.lean_sphincs.len(), n_lean_sphincs);
        let mut expected: Vec<_> = raw_lean_sphincs.iter().map(|v| (v.0, v.1)).collect();
        expected.sort_unstable();
        assert_eq!(claims.lean_sphincs, expected);
        assert_eq!(isa::Stats::TABLES[5], "KECCAK");
        println!("matched: n={} prove_s={:.9} verify_s={:.9} proof={} cycles={} memory={} committed={} keccak={} peak={} code={} tables={:?} binding=ok",
            n_lean_sphincs, prove_time.mean(), verify_time.mean(), sig.to_bytes().len(), stats.cycles,
            stats.memory_used, stats.total_committed, stats.table_heights[5],
            bench_harness::peak_rss_bytes(), aggregation::unified_guest().code_len(), stats.table_heights);
        if let Ok(path) = std::env::var("MATCHED_SAVE") {
            std::fs::write(format!("{path}.proof"), sig.to_bytes()).unwrap();
            std::fs::write(format!("{path}.claims"), claims.to_bytes()).unwrap();
        }
    }
