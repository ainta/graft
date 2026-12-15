# GRAFT homepage

Open [index.html](index.html) locally, or run the following command at the repository root and visit [the preview](http://127.0.0.1:4174/).

```sh
python3 -m http.server 4174 --bind 127.0.0.1 --directory site
```

The page uses the [GRAFT-160 manuscript](../v3/output/pdf/GRAFT-160.pdf), [median setup and signing times](../v3/result/timing.json) and [paired verification times](../v3/result/vector.json). The benchmarks ran on an Apple M4 MacBook Air. Both tables use the Automated quota. Signing and verification used one thread. Setup used ten.

Run `python3 tools/site_downloads.py` to refresh the local PDF, TeX, code, test vectors and Lean archive. Only files in `downloads/` are linked from the page. The citation follows the anonymous manuscript dated 14 December 2026.
