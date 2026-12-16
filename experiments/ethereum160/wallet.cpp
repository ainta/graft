// One cold start per process, replaying only the public test-a fixtures.
// Measure through signature construction, before checking the bytes on disk.
#include <sys/resource.h>
#include <ctime>
#define GP5_EMBED
#include "../../v3/native/lean.cpp"
#include "../../v3/native/gs.hpp"
#if defined(GS_SCALAR) && defined(__ARM_FEATURE_SHA3)
#error "The fallback run must use an Arm target without SHA-3"
#endif
using namespace both;

static unsigned long long peak_bytes() {
    rusage r{};
    check(getrusage(RUSAGE_SELF, &r) == 0, "getrusage");
#if defined(__APPLE__)
    return r.ru_maxrss;
#elif defined(__linux__)
    return 1024ULL * r.ru_maxrss;
#else
#error "Check ru_maxrss units on this platform"
#endif
}

int main(int argc, char** argv) {
    check(argc == 3, "wallet PROFILE MESSAGE_INDEX");
    const unsigned id = std::stoul(argv[1]), i = std::stoul(argv[2]);
    check(id == 1 || id == 72 || id == 77, "wallet profile");
    check(i < 80, "message index");
    const B32 seed = seq<32>(0);
    auto msg = seq<40>(0);
    for (unsigned j = 0; j < 4; ++j) msg[36+j] ^= be32(i)[j];
    Bytes<40> pk{};
    Vec sig;
    Hash kg, sign;
    auto before = peak_bytes();
    auto cpu_start = std::clock();
    Timer wall;
    if (id == 1) {
        lb::Runner signer;
        signer.keygen(kg, seed, 10, 1);
        pk = join(signer.P, signer.root);
        unsigned extra = 0;
        sig = signer.sign_full(sign, msg, 1, extra);
    } else {
        gs::Scheme signer(gs::profile(id));
        signer.keygen(kg, seed, 1);
        pk = signer.pk();
        gs::Stats stats;
        sig = signer.sign(sign, Vec(msg.begin(), msg.end()), {}, 1, stats);
    }
    const double elapsed = wall.elapsed();
    const double cpu = double(std::clock() - cpu_start) / CLOCKS_PER_SEC;
    auto after = peak_bytes();
    const auto path = "../../v3/result/test-a/p" + std::to_string(id) + ".raw";
    std::ifstream f(path, std::ios::binary);
    Vec expected(80 + sig.size());
    f.seekg(i * expected.size());
    f.read(reinterpret_cast<char*>(expected.data()), expected.size());
    check(bool(f), "read public vector");
    check(std::equal(pk.begin(), pk.end(), expected.begin()), "public key");
    check(std::equal(msg.begin(), msg.end(), expected.begin()+40), "message");
    check(std::equal(sig.begin(), sig.end(), expected.begin()+80), "signature");
    std::cout << id << ',' << i << ',' << GS_SIMD << ',' << kg.p << ',' << sign.p << ','
              << before << ',' << after << ',' << std::fixed << std::setprecision(3)
              << 1000*elapsed << ',' << 1000*cpu << '\n';
}
