# The Smallest Three-Connected Disk-Fullerenes with a Prescribed Boundary Length

Zhe Zhang and Renwen Tian

A disk-fullerene is a two-connected cubic plane graph whose outer boundary is a cycle and whose inner faces are pentagons or hexagons. For every boundary length $h \ge 12$, Theorem 1 shows that a three-connected disk-fullerene has at least six hexagons. Up to graph isomorphism, the construction of Deza, Dutour Sikirić and Shtogrin is the unique graph attaining this bound. It has $h+6$ pentagons and $2h+22$ vertices. In particular, the smallest three-connected example with boundary length 12 has 46 vertices.

## Lean verification

The Lean 4.34.1 formalization proves the lower bound, the construction and uniqueness for every boundary length covered by the theorem. The guide gives the definitions, theorem index and kernel replay commands. [Main theorem](lean/DiskFullerene/Main.lean) · [Lean guide](lean/README.md)

## Computational verification

From this paper directory, run `python3 verification/replay.py` to check the 89 extremal constructions for boundary lengths 12 through 100. The same script can reproduce the small-order census in Table 1 using plantri 5.8. [Verification guide](verification/README.md) · [Python script](verification/replay.py)
