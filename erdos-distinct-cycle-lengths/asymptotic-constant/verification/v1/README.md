# Exact check of the five-graph packing

Run `python3 -I -B verify_certificate.py` from this directory with Python 3.10 or later. The [certificate data](five-graph-table.json) give the five graph spectra and the 18 rows of the v1 packing. Each row records the graph, left endpoint, right endpoint and density as exact rational values. The verifier enumerates the cycles and sums the densities on the resulting intervals. To compare the scaling rows with the v1 arXiv source, pass the path to its marked appendix table as the only argument.

The 18 scaling intervals give 53 bounded density intervals with maximum density 1. The exact profit at scale two is $4(R-M)=15680687/6400000>2.45>22/9$.
