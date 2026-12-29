#!/usr/bin/env python3
"""Judge a proof exactly as the automatic check does.

  python3 tools/judge.py check <slug> [--no-sandbox]  the files in your working folder
  python3 tools/judge.py pr --base <ref> --head <ref> the one submission between two commits (CI)

What it adds to `lake comparator`:
* In `pr` mode nothing but the solution files is taken from the submitted commit.  The statement, the
  library, the build files and this script are the ones of the checked-out base.
* On record problems the submitted number is written into the statement before comparing, so Lean
  itself confirms that `claimedN` is that number.  A number hidden behind a definition, a comment or
  `Classical.choose` does not match.
Exit code: 0 accepted, 1 rejected, 2 not a submission or not runnable.
"""
import argparse, json, os, pathlib, re, shutil, signal, subprocess, sys, threading, time

ROOT = pathlib.Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FILE = re.compile(r"problems/([a-z0-9_]+)/Solution(?:\.lean|(?:/[A-Za-z][A-Za-z0-9_]*)+\.lean)")
HOLE = re.compile(r"^def claimedN : ℕ := sorry$", re.M)
VALUE = re.compile(r"^def claimedN : ℕ := ([0-9]{1,9})[ \t]*$", re.M)
MAX_FILES, MAX_BYTES = 200, 20_000_000
MINUTES = 180                                    # default limit; problem.json may set "minutes"


class Stop(Exception):
    def __init__(self, code, text): super().__init__(text); self.code = code


def git(*a, text=True):
    r = subprocess.run(["git", *a], cwd=ROOT, capture_output=True)
    if r.returncode: raise Stop(2, r.stderr.decode(errors="replace").strip())
    return r.stdout.decode() if text else r.stdout


def fetch_submission(base, head):
    """Copy the solution files of `head` over the checkout.  Returns the problem's folder name."""
    names = [n for n in git("diff", "--name-only", "--no-renames", "-z", f"{base}...{head}").split("\0") if n]
    if not names: raise Stop(2, "no changes")
    other = [n for n in names if not FILE.fullmatch(n)]
    if other: raise Stop(2, "not a proof submission: it changes " + ", ".join(other[:5]))
    dirs = {FILE.fullmatch(n)[1] for n in names}
    if len(dirs) != 1: raise Stop(2, "one problem per pull request, please: " + ", ".join(sorted(dirs)))
    d = dirs.pop(); folder = ROOT / "problems" / d
    if not (folder / "Challenge.lean").is_file(): raise Stop(2, f"unknown problem {d}")
    files, size = [], 0
    for row in git("ls-tree", "-r", "-l", "-z", head, "--", f"problems/{d}").split("\0"):
        if not row: continue
        meta, name = row.split("\t", 1); mode, _, sha, n = meta.split()
        if not FILE.fullmatch(name): continue
        if mode != "100644": raise Stop(1, f"{name} is not a plain file")
        files.append((name, sha)); size += int(n)
    if len(files) > MAX_FILES or size > MAX_BYTES: raise Stop(1, f"too large: {len(files)} files, {size} bytes")
    (folder / "Solution.lean").unlink(missing_ok=True); shutil.rmtree(folder / "Solution", ignore_errors=True)
    for name, sha in files:
        p = ROOT / name; p.parent.mkdir(parents=True, exist_ok=True); p.write_bytes(git("cat-file", "blob", sha, text=False))
    return d


class Memory:
    """Fall of the machine's available memory in GB.  The sandbox hides its processes from `time`."""
    def __enter__(self): self.low = self.start = self.now(); self.stop = threading.Event(); threading.Thread(target=self.watch, daemon=True).start(); return self
    def __exit__(self, *_): self.stop.set()
    def watch(self):
        while not self.stop.wait(0.5): self.low = min(self.low, self.now())
    def used(self): return round(self.start - self.low, 1)
    @staticmethod
    def now():
        try: return int(re.search(r"MemAvailable:\s*(\d+)", pathlib.Path("/proc/meminfo").read_text())[1]) / 2**20
        except (OSError, TypeError): return 0.0


def run(cmd, minutes):
    p = subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try: out, err = p.communicate(timeout=60 * minutes)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); p.communicate()
        raise Stop(1, f"over the time limit of {minutes} minutes")
    return p.returncode, out, err


def judge(d, sandbox=True):
    folder = ROOT / "problems" / d; info = json.loads((folder / "problem.json").read_text())
    cfg = json.loads((folder / "comparator.json").read_text()); assert set(cfg["permitted_axioms"]) == AXIOMS
    source = folder / "Solution.lean"
    if not source.is_file(): raise Stop(1, "Solution.lean is missing")
    value, extra = None, []
    if cfg.get("definition_names"):
        found = VALUE.findall(source.read_text(errors="replace"))
        if len(found) != 1: raise Stop(1, "Solution.lean must contain exactly one line `def claimedN : ℕ := <decimal number>`")
        value = int(found[0]); text, n = HOLE.subn(f"def claimedN : ℕ := {value}", (folder / "Challenge.lean").read_text()); assert n == 1
        filled = folder / "ChallengeWithValue.lean"; config = folder / "comparator.with-value.json"; extra = [filled, config]
        cfg = {**cfg, "challenge_module": f"problems.{d}.ChallengeWithValue", "definition_names": []}
        filled.write_text(text); config.write_text(json.dumps(cfg))
    else: config = folder / "comparator.json"
    t = time.time()
    try:
        with Memory() as mem: code, out, err = run(["lake", "comparator", "--json", "--config", str(config.relative_to(ROOT))] + ([] if sandbox else ["--inadvisably-no-sandbox"]), info.get("minutes", MINUTES))
    finally:
        for p in extra: p.unlink(missing_ok=True)
    print(f"checked in {time.time() - t:.0f} s, using about {mem.used()} GB of memory", flush=True)
    try: rep = json.loads(out)
    except ValueError: raise Stop(2, "the comparator gave no report: " + err[-2000:])
    steps = rep.get("report") or {}
    if rep["judgement"] != "accepted" or code:
        bad = [(k, v) for k, v in steps.items() if isinstance(v, dict) and v.get("judgement") == "failure"]
        raise Stop(1, "\n".join(f"{k}: {tail(v)}" for k, v in bad) or json.dumps(rep)[-2000:])
    if not rep.get("sandboxed"): print("note: this run had no sandbox")
    res = {"problem": info["slug"], "accepted": True, "seconds": round(time.time() - t), "memoryGB": mem.used()}
    if value is not None:
        r = info["record"]; now = (r["current"] or {}).get("value")
        res.update(value=value, current=now, improves=now is None or (value < now if r["better"] == "lower" else value > now))
    return res


def tail(step):
    o = step.get("output", {}); s = o.get("str", {}).get("string", ""); p = o.get("proc", {})
    return (s + "\n" + p.get("stdout", "")[-1500:] + p.get("stderr", "")[-1500:]).strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="mode", required=True)
    c = sub.add_parser("check"); c.add_argument("slug"); c.add_argument("--no-sandbox", action="store_true", help="for your own files where bubblewrap is missing")
    p = sub.add_parser("pr"); p.add_argument("--base", required=True); p.add_argument("--head", required=True)
    a = ap.parse_args()
    try:
        d = a.slug.replace("-", "_") if a.mode == "check" else fetch_submission(a.base, a.head)
        if not (ROOT / "problems" / d / "problem.json").is_file(): raise Stop(2, f"unknown problem {d}")
        print(json.dumps(judge(d, not getattr(a, "no_sandbox", False)), indent=2)); print("ACCEPTED by the checker. A person still has to confirm the statement and the novelty.")
    except Stop as e:
        print(("REJECTED: " if e.code == 1 else "NOT JUDGED: ") + str(e)); return e.code
    return 0


if __name__ == "__main__": sys.exit(main())
