//! Read a serialized proof and its claims in a fresh process without signer input.
//! GRAFT_ID selects a bytecode file locally built from this artifact.
use aggregation::{AggregateClaims, AggregateProof};
use std::fs;

fn main() {
    let mut args = std::env::args().skip(1);
    let mut count = 0;
    assert!(std::env::var_os("GRAFT_ID").is_some());
    for stem in args.by_ref() {
        let c = fs::read(format!("{stem}.claims")).expect("claim file");
        let p = fs::read(format!("{stem}.proof")).expect("proof file");
        let claims = AggregateClaims::from_bytes(&c).expect("claim format");
        let proof = AggregateProof::from_bytes(&p).expect("proof format");
        assert_eq!(c, claims.to_bytes());
        assert_eq!(p, proof.to_bytes());
        assert!(claims.lean_xmss.is_empty());
        assert!(!claims.lean_sphincs.is_empty());
        assert!(claims.da_commitment.is_none());
        assert!(proof.verify(&claims));
        // Change a message byte or a public-key byte, keeping the list sorted.
        for i in [35, 0] {
            let mut changed = claims.clone();
            changed.lean_sphincs[0].1[i] ^= 1;
            changed.lean_sphincs.sort_unstable();
            assert!(!proof.verify(&changed));
        }
        println!("verified {} frame claims in {}", claims.lean_sphincs.len(), stem);
        count += 1;
    }
    assert!(count > 0);
}
