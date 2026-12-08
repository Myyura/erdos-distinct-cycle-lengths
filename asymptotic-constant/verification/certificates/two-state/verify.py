"""Verify both finite checks for the published two-state price."""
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

from two_state import cert, price

cert()
price()
print("Verified 8036 catalog entries and the upper area bound 2.4856437801652563.")
