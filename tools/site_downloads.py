"""Assemble the static homepage downloads from the checked GRAFT-160 snapshot."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
V3 = ROOT / "v3"
OUT = ROOT / "site/downloads"


def package(name, files):
    manifest = "".join(f"{sha256(data).hexdigest()}  {path}\n" for path, data in sorted(files.items()))
    with ZipFile(OUT / (name + ".zip"), "w") as archive:
        for path, data in sorted({**files, "SHA256SUMS": manifest.encode()}.items()):
            info = ZipInfo(f"{name}/{path}", date_time=(2026, 12, 14, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, ZIP_DEFLATED, compresslevel=6)


def build():
    OUT.mkdir(parents=True, exist_ok=True)
    for src in ["pdf/GRAFT-160.pdf", "GRAFT-160-Lean.zip", "GRAFT-160-TeX.zip"]:
        shutil.copyfile(V3 / "output" / src, OUT / Path(src).name)

    paths = ["src/check.py", "upstream/sphincs.py", "upstream/LICENSE-MIT", "upstream/COMMIT",
             "result/parameters.json", "result/wallet.json", "reference/gp5.py", "reference/params.py"]
    common = {p: (V3 / p).read_bytes() for p in paths}
    code = common.copy()
    for p in ["code/sponge.hpp", "native/gs.cpp", "native/gs.hpp", "native/common.hpp",
              "native/keccak2.hpp", "native/params.inc", "native/LICENSE-MIT"]:
        code[p] = (V3 / p).read_bytes()
    vectors = common.copy()
    names = []
    for item in json.loads((V3 / "result/timing.json").read_bytes()):
        ident = item["id"]
        stem = f"result/test-a/p{ident}"
        raw = (V3 / (stem + ".raw")).read_bytes()
        size = item["bytes"] + 80
        if sha256(raw).hexdigest() != item["raw_sha256"] or len(raw) != size * item["samples"]:
            raise ValueError(stem)
        names.append(f'| {ident} | {item["name"]} | {item["bytes"]:,} |')
        for dest in (code, vectors):
            dest[stem + ".pk"] = raw[:40]
            dest[stem + ".sig"] = raw[80:size]
            dest[stem + ".raw"] = raw[:size] if dest is code else raw
    usage = """
Use Python 3.13 and PyCryptodome. Run these commands from the extracted directory.

```sh
python3 -m pip install pycryptodome
python3 src/check.py result/test-a --sign
```

Each `pID.raw` record contains a 40-byte public key, a 40-byte message and a fixed-length signature. The separate `.pk` and `.sig` files hold the first key and signature. The scalar Python signer checks the first GRAFT signature for each profile using its supplied upper authentication path. All inputs are public test fixtures.

| ID | Profile | Signature bytes |
|---:|---|---:|
""" + "\n".join(names) + "\n"
    code["README.md"] = ("""# GRAFT-160 reference code

The package includes the C++17 implementation, a Python verifier and one test vector per profile. To build the native program on a little-endian host and verify the Relay example, run

```sh
c++ -std=c++17 -O3 -pthread native/gs.cpp -o gp5
python3 -c 'from pathlib import Path; Path("message").write_bytes(bytes(range(40))); Path("context").write_bytes(b"")'
./gp5 verify 68 result/test-a/p68.pk result/test-a/p68.sig message context
```
""" + usage).encode()
    vectors["README.md"] = ("""# GRAFT-160 test vectors

This package contains 80 signatures for each of the ten GRAFT profiles and two leanSPHINCS comparison profiles.
""" + usage).encode()
    package("GRAFT-160-code", code)
    package("GRAFT-160-vectors", vectors)


if __name__ == "__main__":
    build()
