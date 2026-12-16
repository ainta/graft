# Website tools

Edit the pages and assets in `website/`. Run `python3 tools/website/export.py` from the repository root to refresh the standalone page and the local ZIP. The offline page embeds the CSV and JSON data. Source and measurement links open GitHub.

To check the layout and test the packaged downloads, run `python3 -m http.server 4173 --bind 127.0.0.1 --directory website` in another terminal at the repository root. Install Playwright for Python and run `python3 tools/website/qa.py`. The script uses Google Chrome on macOS or Playwright Chromium elsewhere.

