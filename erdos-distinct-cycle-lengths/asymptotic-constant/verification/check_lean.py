"""Build the paper modules serially in a fresh directory and check the axiom report."""
import ctypes
import fcntl
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1] / "lean"
RSS_LIMIT_MIB = 2800
ALLOW = {"propext", "Quot.sound", "Classical.choice"}
MODULE = re.compile(r"^(?:public )?import (?:all )?([\w.]+)$", re.MULTILINE)
AXIOM = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")

def imports(path):
    return MODULE.findall(path.read_text())

def proof_order(main_only=False):
    files = {".".join(p.relative_to(ROOT).with_suffix("").parts): p
             for p in (ROOT / "DistinctCycleLengths").rglob("*.lean")}
    order = {}
    def visit(name):
        if name in order:
            return
        for dep in imports(files[name]):
            if dep.startswith("DistinctCycleLengths."):
                visit(dep)
        order[name] = files[name]
    if main_only:
        visit("DistinctCycleLengths.CurrentMainAudit")
        return list(order.values())
    for dep in imports(ROOT / "DistinctCycleLengths.lean"):
        visit(dep)
    extras = set(files) - set(order)
    if extras and any((parent / ".git").exists() for parent in ROOT.parents):
        # The research checkout can contain unfinished, untracked proof modules.
        # Every committed module must still be reachable from the public root.
        tracked = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "DistinctCycleLengths"], cwd=ROOT
        ).split(b"\0")
        tracked_modules = {".".join(Path(os.fsdecode(p)).with_suffix("").parts)
                           for p in tracked if p.endswith(b".lean")}
        if tracked_modules:
            extras &= tracked_modules
    if extras:
        sys.exit(f"Modules missing from the verification root: {sorted(extras)}")
    return [*order.values(), ROOT / "DistinctCycleLengths.lean", ROOT / "Audit.lean"]

def read_rss(pid):
    if sys.platform == "darwin":
        info = (ctypes.c_uint64 * 12)()
        size = libproc.proc_pidinfo(pid, 4, 0, ctypes.byref(info), ctypes.sizeof(info))
        return info[1] if size else 0
    if sys.platform.startswith("linux"):
        try:
            for line in Path(f"/proc/{pid}/status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) * 1024
        except FileNotFoundError:
            pass
    return 0

def check(path, build, lean, env):
    rel = path.relative_to(ROOT)
    out = (build / rel).with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    command = [lean, "-j1", "-M4300", "-DwarningAsError=true", "-o", out, rel]
    lock_path = os.environ.get("DCL_BUILD_LOCK", Path(tempfile.gettempdir()) / "distinct-cycle-lengths-lean.lock")
    with open(lock_path, "a") as lock, tempfile.TemporaryFile(mode="w+") as log:
        fcntl.flock(lock, fcntl.LOCK_EX)
        proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=log, stderr=log)
        peak = 0
        try:
            while proc.poll() is None:
                peak = max(peak, read_rss(proc.pid))
                if peak > RSS_LIMIT_MIB * 1024**2:
                    proc.terminate()
                    sys.exit(f"{rel} reached the {RSS_LIMIT_MIB} MiB RSS guard")
                time.sleep(0.05)
        finally:
            if proc.poll() is None:
                proc.send_signal(signal.SIGTERM)
            proc.wait()
        log.seek(0)
        output = log.read()
    if proc.returncode:
        sys.exit(f"{rel}\n{output}")
    print(f"checked {rel} ({peak / 1024**2:.0f} MiB sampled RSS)", flush=True)
    return output

def audit(output, source=ROOT / "Audit.lean"):
    expected = re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M)
    reports = dict(AXIOM.findall(output))
    if not expected or reports.keys() != set(expected):
        sys.exit(f"Incomplete axiom report\n{output}")
    used = {a.strip() for names in reports.values() for a in names.split(",") if a.strip()}
    if used - ALLOW:
        sys.exit(f"Unapproved axiom dependencies: {sorted(used - ALLOW)}")
    print(f"Audited {len(expected)} declarations. Dependencies: {', '.join(sorted(used))}")

if __name__ == "__main__":
    args = sys.argv[1:]
    if any(arg not in {"--imports", "--main-theorems"} for arg in args):
        sys.exit("usage: check_lean.py [--main-theorems] [--imports]")
    main_only = "--main-theorems" in args
    order = proof_order(main_only)
    if "--imports" in args:
        print(" ".join(sorted({dep for p in order for dep in imports(p) if dep.startswith("Mathlib.")})))
        sys.exit(0)
    if sys.platform not in {"linux", "darwin"}:
        sys.exit("The resident-memory guard supports Linux and macOS.")
    if sys.platform == "darwin":
        libproc = ctypes.CDLL("/usr/lib/libproc.dylib")
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        sys.exit("From the lean directory run: lake env python3 ../verification/check_lean.py")
    with tempfile.TemporaryDirectory(prefix="distinct-cycle-lengths-") as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + os.environ["LEAN_PATH"])
        for source in order:
            output = check(source, build, lean, env)
        audit(output, order[-1])
