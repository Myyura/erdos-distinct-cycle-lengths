# Computational verification

From the `verification/` directory, run the following command to construct the dual triangulations for $12 \le h \le 100$ and check their vertex links, Euler characteristic and degree counts. The script requires only Python 3 and its standard library. [Replay script](replay.py)

```sh
python3 replay.py
```

With plantri 5.8 installed, the following command also reproduces Table 1 of the paper. It enumerates the 456,957 simple sphere triangulations of orders 18 through 27 with minimum degree at least five and checks the counts for boundary lengths 11 through 14 with at most six hexagons. [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/)

```sh
python3 replay.py --plantri /path/to/plantri
```
