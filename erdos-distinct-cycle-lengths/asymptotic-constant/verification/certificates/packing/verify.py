"""Reconstruct the packing and check the certified lower bound."""
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Verification requires Python without -O.")

root = Path(__file__).resolve().parent
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if sha256((root / name).read_bytes()).hexdigest() != digest:
        raise ValueError(f"Unexpected SHA-256 for {name}")
sys.path.insert(0, str(root))

import json
import fixed
import moving

capacity = fixed.go()
fields = ['start', 'cap', 'q', 'Ubefore', 'Xbefore', 'T', 'params', 'coef']
encoding = json.dumps([capacity[k] for k in fields], separators=(",", ":")).encode("ascii")
if sha256(encoding).hexdigest() != "3bffe8c0d794a26e727102f21fc7c5724ecce39511581c9bc2d64285c8267499":
    raise ValueError("The reconstructed fixed capacity or its auxiliary integrals changed")
print("969 fixed rows, 49052 integration endpoints, 15365 capacity cells.")
moving.replay(capacity)
