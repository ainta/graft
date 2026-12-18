# Native wallet verification on AWS

Wallet-Core uses 391 Keccak-f permutations per verification. Its 3,819-byte signature is 43.6% smaller than leanSPHINCS Standard's. Wallet uses 20 fewer bytes and signs faster with a cached tree. Both GRAFT profiles take longer to build from the seed.

## Results

We used one physical CPU core for signing and verification. The last column measures 16 independent signatures under 16 distinct keys. All profiles use 40-byte keys and messages and a limit of 130,687 signing requests per key. Key generation used four cores. Times are medians.

| Processor | Scheme | Build from seed | Cached sign | Verify one | Verify 16 |
|:--|:--|--:|--:|--:|--:|
| Graviton4 | **GRAFT Wallet-Core** | 442.3 ms | 19.12 ms | 90.6 µs | 959.1 µs |
| Graviton4 | leanSPHINCS Standard | 22.1 ms | 12.08 ms | 152.8 µs | 2,128.5 µs |
| Graviton4 | GRAFT Wallet | 548.7 ms | 11.32 ms | 125.6 µs | 1,359.2 µs |
| Xeon 8488C | **GRAFT Wallet-Core** | 150.7 ms | 6.96 ms | 59.2 µs | 351.5 µs |
| Xeon 8488C | leanSPHINCS Standard | 7.4 ms | 4.01 ms | 71.2 µs | 737.7 µs |
| Xeon 8488C | GRAFT Wallet | 182.9 ms | 3.94 ms | 81.1 µs | 484.6 µs |

On Xeon, Wallet took longer than leanSPHINCS to verify a single signature. The GRAFT path contains a sequence of dependent hashes. Independent messages supply additional parallel work. Both GRAFT profiles verified groups of 16 faster than the baseline on both CPUs. These are direct CPU checks. The EVM and leanVM measurements use different code.

## Reproduce

The command `python3 check.py` checks the recorded timings, signature digests and paired comparisons using the Python standard library. It takes no cloud credentials.

Run these commands from this directory with Clang 18, Python 3, Bash and patch. The script reconstructs the reference and optimized implementations under build/run, checks their SHA-256 digests, then builds and compares them. The [original sources](../../../wallet-study/native/) stay intact.

~~~sh
CXX=clang++-18 ./run.sh --quick
CXX=clang++-18 ./run.sh --cpus 1,2,3,4
python3 -m pip install -r requirements.txt
cd build/run
python3 validate.py .build/measurements
~~~

On an Apple Silicon Mac, use CXX=clang++ and the quick command. The Linux builds target Arm SHA-3 or Intel AVX-512F. The compiler was Clang 18.1.3 with `-O3 -DNDEBUG -std=c++17`, `-mcpu=native` and SHA-3 on Arm, or `-march=native` on x86. The measured instances were c8g.metal-24xl and c7i.metal-24xl running Ubuntu 24.04. The first chosen CPU handles signing and verification. Select four physical cores on one NUMA node.

## Implementation

The [tree evaluator](wallet-study/native/graft-wide.inc) advances independent owners in lockstep. The [shared hash kernels](wallet-study/native/wide.hpp) also handle FORS and WOTS chains in the [leanSPHINCS implementation](wallet-study/native/lean-wide.inc). The [group verifier](batch.hpp) can interleave the dependency chains of different messages. Its result is true exactly when every check succeeds. Each signature keeps its original byte encoding.

On Graviton4 we combine integer and vector instructions to evaluate eight independent Keccak states in groups of three, three and two. On Xeon we use eight AVX-512 lanes. A separate single-state implementation moves through a six-round cycle of register layouts. Both schemes use the same kernels. The combined source selects the schedules that were measured separately on the two machines.

The study used 80 messages for each of three public seeds. Each single-signature timing averages 16 checks. Each group timing uses one of four disjoint sets of 16 public keys. There were 108 group timings per variant. Two signing warmups per key were excluded. The controller compared the complete signatures and logical permutation counts after timing. A Python replay checked all 720 timed records and the 192 group inputs. The new machine code has functional tests. It has no proof of equivalence to the formal algorithms.

[Medians and quartiles](measurements/native-summary.csv) · [Effects and paired ratios](measurements/native-effects.csv) · [Graviton4 rows](measurements/graviton4/) · [Xeon rows](measurements/xeon/) · [Record digests](measurements/crosscheck.csv)
