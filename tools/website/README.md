# Website tools

Edit the pages and assets in `website/`. Run `python3 tools/website/export.py` from the repository root to refresh the standalone page and the local ZIP. The export embeds the downloads under `website/downloads/` so the offline page also works without a server.

To check the layout and test the packaged downloads, start the local server on port 4173 as described in the main README. Install Playwright for Python and run `python3 tools/website/qa.py`. The script uses Google Chrome on macOS or Playwright Chromium elsewhere.

