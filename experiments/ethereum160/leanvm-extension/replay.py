"""Check the public statement and replay proofs with an independent process."""
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
bin_dir = work / 'target/release'
fixtures = root.parent / 'simd/fixtures'
messages = None
n = 16
for profile, width in [(1, 6772), (77, 3819), (72, 3799)]:
    source = fixtures / f'same-{profile}.raw'
    record = width + 80
    buf = source.read_bytes()
    if len(buf) != 64*record:
        raise ValueError('wrong fixture size')
    claims = [buf[i*record:i*record+80] for i in range(n)]
    current = [c[40:] for c in claims]
    if len({c[:40] for c in claims}) != n or len(set(current)) != n:
        raise ValueError('keys and messages must be distinct')
    if messages is not None and current != messages:
        raise ValueError('the message sequence changed')
    messages = current
    stem = work / f'leaf-{profile}'
    env = {k: v for k,v in os.environ.items() if not k.startswith(('MATCHED_', 'GRAFT_', 'DBG_', 'LEANVM_', 'RAYON_'))}
    env.update(GRAFT_ID=str(profile), RAYON_NUM_THREADS='4')
    cmd = [bin_dir/'leanvm-bench', '--prover', 'experimental', 'aggregate',
           '--sphincs', str(n), '--log-inv-rate', '1', '--repeat', '1',
           '--threads', '4', '--cooldown', '0']
    with stem.with_suffix('.log').open('w') as log:
        subprocess.run(cmd, cwd=work/'leanVM',
                       env=dict(env, MATCHED_BATCH=str(source), MATCHED_SAVE=str(stem)),
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    data = stem.with_suffix('.claims').read_bytes()
    if (len(data) != 17+80*n or data[:8] != bytes(8) or data[-1] != 0
            or int.from_bytes(data[8:16], 'little') != n
            or sorted(claims) != sorted(data[i:i+80] for i in range(16,len(data)-1,80))):
        raise ValueError('incorrect public claim')
    subprocess.run([bin_dir/'check-proof', stem], cwd=work/'leanVM', env=env, check=True)
