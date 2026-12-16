// Included after Config and profile(), before the existing GP5 witness code.
// This test harness selects one scheme per process. The official branch uses
// the original guest AND host hint path, including the native 20-byte slots.
pub(super) fn source() -> Option<&'static str> {
    static GUEST: OnceLock<String> = OnceLock::new();
    config().map(|p| {
        GUEST.get_or_init(|| {
            let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join(format!("../../guests/gp5_{}.py", p.id));
            std::fs::read_to_string(file).expect("GP5 guest")
        }).as_str()
    })
}
pub fn fixture(path: &str, from: usize, to: usize) -> Vec<(Key, Message, Transport)> {
    let bytes = std::fs::read(path).expect("public fixture");
    let width = config().map_or(lean_sphincs::SIG_SIZE, |p| p.size);
    let record = 80 + width;
    assert_eq!(bytes.len() % record, 0);
    assert!(bytes.len() / record >= to);
    bytes.chunks_exact(record).take(to).skip(from).map(|chunk| {
        let pk = Key::from_bytes(chunk[..40].try_into().unwrap());
        let msg = chunk[40..80].try_into().unwrap();
        assert_eq!(chunk[72..80], [0; 8]);
        let mut buf = [0u8; lean_sphincs::SIG_SIZE];
        buf[..width].copy_from_slice(&chunk[80..]);
        let sig = Transport::from_bytes(&buf);
        assert_eq!(sig.to_bytes(), buf);
        if config().is_none() {
            assert!(lean_sphincs::verify(&pk, &msg, &sig));
        }
        (pk, msg, sig)
    }).collect()
}
pub(super) fn hints(
    p: &Config,
    pk: &Key,
    signature: &Transport,
    msg: &Message,
) -> Result<SubHints, AggregateError> {
    let sig = signature.to_bytes();
    assert!(sig[p.size..].iter().all(|v| *v == 0));
    assert_eq!(msg[32..], [0; 8]);
    gp_advice(p, &pk.to_bytes(), &sig[..p.size], msg[..32].try_into().unwrap())
}
