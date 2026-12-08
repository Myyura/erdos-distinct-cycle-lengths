"""Replay Sections 5 and 7 of the revised article from the bundled inputs."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
INPUTS = HERE / "inputs"
ARCHIVES = {
    "packing-certificate": "5e1a98df2d05ae433db8150a68e04ad32819e843ed70bf8ee92210246bd9be1a",
    "two-state-certificate": "b86f10c4c193a4e343824d8bb19abf056c7c7b2f54cb27a73758f49924ad9775",
}


def run(script, *arguments, cwd):
    subprocess.run([sys.executable, "-I", "-S", "-B", script, *arguments],
                   cwd=cwd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel-replay", action="store_true",
                        help="also run all 57 upstream finite checks with one worker")
    args = parser.parse_args()
    run(HERE / "verify_five_graphs.py", INPUTS / "five-graph-table.json", cwd=HERE)
    run(HERE / "verify_rescaled_lower.py", cwd=HERE)
    run(HERE / "verify_trapezoid_upper.py", cwd=HERE)
    for name, digest in ARCHIVES.items():
        archive = INPUTS / (name + ".zip")
        if sha256(archive.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected SHA-256 for {archive.name}")
        with tempfile.TemporaryDirectory(prefix="distinct-cycle-numerics-") as scratch:
            with ZipFile(archive) as bundle:
                bundle.extractall(scratch)
            root = Path(scratch) / name
            visible_sources = HERE / "certificates" / name.removesuffix("-certificate")
            for script in root.glob("*.py"):
                if (visible_sources / script.name).read_bytes() != script.read_bytes():
                    raise ValueError(f"Published source differs from the archive: {script.name}")
            run("verify.py", cwd=root)
            if args.kernel_replay and name == "two-state-certificate":
                run("kernel-replay.pyz", "--jobs", "1", cwd=root)


if __name__ == "__main__":
    main()
