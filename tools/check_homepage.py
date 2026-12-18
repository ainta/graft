"""Check the published tables and manuscript against the release files."""
import csv
import re
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
V3 = ROOT / "v3"


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self.meta = {}
        self.rows = []
        self.cell = None

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if tag == "meta" and "name" in attr:
            self.meta[attr["name"]] = attr["content"]
        if tag in ("a", "link", "img"):
            self.links.append(attr["src" if tag == "img" else "href"])
        if tag == "tr":
            self.rows.append([])
        if tag == "br" and self.cell is not None:
            self.cell += " "
        if tag in ("th", "td"):
            self.cell = ""

    def handle_data(self, data):
        if self.cell is not None:
            self.cell += data

    def handle_endtag(self, tag):
        if tag in ("th", "td"):
            self.rows[-1].append(" ".join(self.cell.split()))
            self.cell = None


def check():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    page = Page()
    page.feed((SITE / "index.html").read_text())
    page.close()
    tex = (V3 / "paper/GRAFT-160.tex").read_text()
    for field in ("title", "author"):
        assert "pdf" + field + "={" + page.meta["citation_" + field] + "}" in tex
    assert page.meta["citation_pdf_url"] == "https://graftsig.org/downloads/GRAFT-160.pdf"
    assert (SITE / "downloads/GRAFT-160.pdf").read_bytes() == (V3 / "output/pdf/GRAFT-160.pdf").read_bytes()
    with ZipFile(V3 / "output/GRAFT-160-TeX.zip") as archive:
        assert archive.read("GRAFT-160.tex").decode() == tex
    snapshot = re.search(r"github\.com/ainta/graft/tree/([0-9a-f]{40})", tex).group(1)
    for link in page.links:
        url = urlsplit(link)
        assert not url.path.lower().endswith(".zip"), link
        if not url.netloc:
            assert (SITE / url.path).is_file(), link
        elif url.netloc == "github.com" and url.path.startswith("/ainta/graft/"):
            _, _, _, kind, revision, *rest = url.path.split("/")
            assert kind in ("blob", "tree") and revision in (snapshot, "eprint-v1"), link
            assert ROOT.joinpath(*rest).exists(), link
    assert ["Signature", "3,819 B", "6,772 B", "3,799 B"] in page.rows
    assert ["Verification permutations", "391", "920", "567"] in page.rows
    assert ["Cached tree", "49,140 B", "41,140 B", "49,140 B"] in page.rows
    with (ROOT / "experiments/ethereum160/simd/measurements/native-summary.csv").open() as source:
        medians = {(r["cpu"], r["id"], r["metric"]): float(r["median"])
                   for r in csv.DictReader(source) if r["mode"] == "tuned"}
    for label, cpu in [("AWS Graviton4", "c8g"), ("Intel Xeon 8488C", "c7i")]:
        start = page.rows.index([label]) + 1
        for i, (name, metric, digits, unit) in enumerate([
            ("Build from seed", "keygen_4_ms", 1, "ms"), ("Cached sign", "sign_ms", 2, "ms"),
            ("Verify one", "verify_us", 1, "µs"), ("Verify 16", "batch_us", 1, "µs"),
        ]):
            row = [name] + [f"{medians[cpu, p, metric]:,.{digits}f} {unit}" for p in ("77", "1", "72")]
            assert page.rows[start + i] == row, (label, row)
    print("Homepage, release links, manuscript and 24 AWS medians agree.")


if __name__ == "__main__":
    check()
