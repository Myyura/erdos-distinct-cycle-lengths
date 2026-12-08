"""Replay the 18-row five-graph packing from arXiv v1."""
from pathlib import Path
from runpy import run_path


if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    verifier = run_path(str(directory.parent / "verify_five_graphs.py"))
    verifier["main"](directory / "five-graph-table.json")
