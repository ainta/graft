// Replay only public verifier examples. Offline, with a fresh in-memory database per call.
use revm::{
    bytecode::Bytecode,
    context::TxEnv,
    database::InMemoryDB,
    primitives::{hardfork::SpecId, hex, keccak256, Address, Bytes, TxKind},
    state::AccountInfo,
    Context, ExecuteEvm, MainBuilder, MainContext,
};
use std::{env, fs, path::PathBuf};

fn execute(code: &Bytecode, input: &[u8], spec: SpecId) -> u64 {
    let to = Address::repeat_byte(0x24);
    let mut db = InMemoryDB::default();
    db.insert_account_info(to, AccountInfo::default().with_code(code.clone()));
    let mut evm = Context::mainnet()
        .modify_cfg_chained(|cfg| cfg.set_spec_and_mainnet_gas_params(spec))
        .modify_block_chained(|b| b.basefee = 0)
        .with_db(db)
        .build_mainnet();
    let tx = TxEnv::builder()
        .caller(Address::repeat_byte(0x21))
        .kind(TxKind::Call(to))
        .gas_limit(2_000_000)
        .data(Bytes::copy_from_slice(input))
        .build()
        .unwrap();
    let result = evm.transact(tx).unwrap().result;
    assert!(result.is_success(), "{spec:?} {result:?}");
    assert!(result.output().unwrap().is_empty() && result.logs().is_empty());
    // Subtract intrinsic gas for the ordinary call, including calldata. An empty
    // account executes no code. Use spent gas before the post-Prague data floor.
    result.gas().total_gas_spent()
}
fn main() {
    let root = PathBuf::from(env::args().nth(1).expect("path to v3/result"));
    let frames = env::args()
        .nth(2)
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("frames"));
    let official = frames == root.join("frames");
    println!(
        "profile,id,key_index,sample,bytes,py_evm_cancun,revm_cancun,revm_osaka,revm_amsterdam"
    );
    let evm = root.join("evm");
    let mut count = 0;
    for id in [0, 1, 61, 62, 63, 64, 65, 67, 68, 71, 72, 77] {
        let src = fs::read_to_string(evm.join(format!("p{id}.csv"))).unwrap();
        let fields: Vec<Vec<&str>> = src
            .lines()
            .skip(1)
            .map(|s| s.split(',').collect())
            .collect();
        let size = fields[0][3].parse::<usize>().unwrap();
        let name = match id {
            0 => "leanSPHINCS Automated",
            1 => "leanSPHINCS Standard",
            _ => fields[0][1],
        };
        let code_id = if id == 1 { 0 } else { id };
        let code = hex::decode(
            fs::read_to_string(evm.join(format!("p{code_id}.hex")))
                .unwrap()
                .trim(),
        )
        .unwrap();
        assert_eq!(code.len(), fields[0][4].parse::<usize>().unwrap());
        let code = Bytecode::new_legacy(code.into());
        let empty = Bytecode::default();
        if official {
            assert!(frames.join(format!("p{id}-k0.raw")).exists());
        }
        for k in 0..16 {
            let p = frames.join(format!("p{id}-k{k}.raw"));
            if !p.exists() {
                continue;
            }
            let raw = fs::read(p).unwrap();
            assert!(!raw.is_empty() && raw.len() % (size + 80) == 0);
            if k == 0 && official {
                assert_eq!(raw.len(), fields.len() * (size + 80));
            }
            for (i, b) in raw.chunks_exact(size + 80).enumerate() {
                let (pk, msg, sig) = (&b[..40], &b[40..80], &b[80..]);
                assert_eq!(&msg[32..], &[0u8; 8]);
                let input = [keccak256(pk).as_slice(), &msg[..32], pk, sig].concat();
                let measure = |spec| execute(&code, &input, spec) - execute(&empty, &input, spec);
                let cancun = measure(SpecId::CANCUN);
                let osaka = measure(SpecId::OSAKA);
                let amsterdam = measure(SpecId::AMSTERDAM);
                let expected = if k == 0 && official {
                    assert_eq!(i, fields[i][2].parse::<usize>().unwrap());
                    assert_eq!(cancun, fields[i][5].parse::<u64>().unwrap(), "{name} {i}");
                    fields[i][5]
                } else {
                    ""
                };
                println!("{name},{id},{k},{i},{size},{expected},{cancun},{osaka},{amsterdam}");
                count += 1;
            }
        }
    }
    assert!(count > 0);
    eprintln!("Verified {count} public records");
}
