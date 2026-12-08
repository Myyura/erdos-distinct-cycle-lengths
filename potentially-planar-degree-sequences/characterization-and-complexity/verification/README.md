# Verification and computational checks

Run the commands below from this directory. The [Lean project](../lean/README.md) includes the theorem index and build instructions.

## Check the Lean proofs

```sh
sh verify.sh
```

The script builds the pinned project, checks the principal declarations and their axioms, and replays the recognition and budget modules with Lean's kernel checker. It checks all local imports of the graph library and writes the graph replay log to `../lean/.lake/kernel-primary.log`. The replay requires Python 3.9 or later. [Kernel replay options](REPLAY.md) · [Sparse classification audit](STATUS.md)

To check the source files, lockfiles, licenses, verification programs and input data against the [SHA-256 manifest](lean-sources.sha256), run the following from this directory.

```sh
(cd .. && shasum -a 256 -c verification/lean-sources.sha256)
```

On Linux, `sha256sum -c` is equivalent.

## Computational checks

The sparse check searches for a planar realization of each positive graphic degree multiset in the two ranges through ten vertices. It needs Python and NetworkX. The interval test uses the bundled graph-atlas data through seven vertices. An independent check of the two equality layers enumerates spanning subgraphs of triangulations using a C++17 compiler. It and the midpoint census require a [plantri executable](https://users.cecs.anu.edu.au/~bdm/plantri/).

```sh
python3 check_sequences.py --max-order 10
python3 scripts/interval_degree_balances.py --atlas
python3 scripts/midpoint_census.py --plantri /path/to/plantri
python3 scripts/sparse_subgraphs.py --plantri /path/to/plantri
```

The sparse search finds one obstruction among 3,290 lists below the upper layer and 200 among 1,066 on it. On the two equality layers the spanning-subgraph check examines 1,968 positive graphic degree multisets through ten vertices and finds 201 obstructions. The midpoint search finds no missing integer midpoint of two triangulation degree lists on four through twelve vertices. At thirteen vertices it finds five missing midpoints among 947 distinct profiles of 49,566 triangulations. [Verification scripts](scripts/)
