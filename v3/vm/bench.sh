#!/bin/sh
# Keep the machine free of other builds while running this comparison.
set -eu
python3 -u vm/run.py vm-a frame 16 3 0 67 62 63 64 61 65 68 1 71 72 77
python3 -u vm/run.py vm-b frame 16 3 77 72 71 1 68 65 61 64 63 62 67 0
python3 -u vm/run.py vm-c frame 16 3 63 65 68 0 61 72 64 67 71 1 77 62
for n in 1 4 8;do
  python3 -u vm/run.py vm-batch frame "$n" 3 0 67 68 62 64
done
python3 vm/report.py
python3 vm/replay.py
