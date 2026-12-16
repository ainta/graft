# GRAFT homepage

Open [index.html](index.html) locally, or run the following command at the repository root and visit [the preview](http://127.0.0.1:4174/).

```sh
python3 -m http.server 4174 --bind 127.0.0.1 --directory site
```

The page uses the [GRAFT-160 manuscript](../v3/output/pdf/GRAFT-160.pdf), [median setup and signing times](../v3/result/timing.json) and [paired verification times](../v3/result/vector.json). The benchmarks ran on an Apple M4 MacBook Air. Both tables use the Automated quota. Signing and verification used one thread. Setup used ten.

The homepage links directly to the PDF and to the corresponding source, proofs and test vectors on GitHub. Run `python3 tools/site_downloads.py` to refresh the PDF and offline packages. The citation follows the 14 December 2026 manuscript by Sunghyeon Jo (QED).

## Publishing

The [Pages workflow](../.github/workflows/pages.yml) publishes the homepage and downloads to [graftsig.org](https://graftsig.org/) when changes to `site/` or the workflow reach `main`. Include new top-level assets in the staging step. To republish manually, run **Publish GRAFT homepage** from the Actions tab on `main`.

Manage the custom domain in [Pages settings](https://github.com/ainta/graft/settings/pages) and the DNS records at Porkbun. Use [GitHub’s current DNS targets](https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/managing-a-custom-domain-for-your-github-pages-site) when updating the records.
