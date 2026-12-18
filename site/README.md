# GRAFT homepage

Open [index.html](index.html) locally, or run the following command at the repository root and visit [the preview](http://127.0.0.1:4174/).

```sh
python3 -m http.server 4174 --bind 127.0.0.1 --directory site
```

The homepage compares GRAFT Wallet-Core and Wallet with leanSPHINCS-160 Standard at 130,687 signing requests per target key. It uses [the pinned research snapshot](https://github.com/ainta/graft/tree/c5c74d93c560511749d02f54873453f1c16cf019) for the [AWS medians](../experiments/ethereum160/simd/measurements/native-summary.csv) and [formal statements](../v3/lean/Graft/FastTargets.lean). The two machines use the same optimized Keccak routines for both schemes on each architecture. The build column uses four cores. The other operations use one.

The manuscript by Sunghyeon Jo (QED) is dated 17 December 2026. The [PDF](downloads/GRAFT-160.pdf) matches the [standalone LaTeX source](../v3/paper/GRAFT-160.tex). Run `python3 tools/site_downloads.py` from the repository root to refresh the local downloads. The page links to the PDF and to source files on GitHub.

Run `python3 tools/check_homepage.py` to check the tables, source links and paper metadata before publishing.

## Publishing

The [Pages workflow](../.github/workflows/pages.yml) publishes the homepage and downloads to [graftsig.org](https://graftsig.org/) when changes to `site/` or the workflow reach `main`. Include new top-level assets in the staging step. To republish manually, run **Publish GRAFT homepage** from the Actions tab on `main`.

Manage the custom domain in [Pages settings](https://github.com/ainta/graft/settings/pages) and the DNS records at Porkbun. Use [GitHub’s current DNS targets](https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/managing-a-custom-domain-for-your-github-pages-site) when updating the records.
