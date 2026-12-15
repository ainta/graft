"""Use the exact reference parameter sets for the matched Ethereum trials."""
from pathlib import Path
import sys
from math import comb, ceil, prod
here = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(here.parent/"reference"))
from sets import profiles as all_profiles
from params import words, U, K
from check import Ethereum as EthReference
profiles = sorted((p for p in all_profiles if 15 <= p.id <= 20), key=lambda p: p.id)
assert [p.id for p in profiles] == list(range(15,21))

