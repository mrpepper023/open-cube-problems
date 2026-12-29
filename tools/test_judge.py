#!/usr/bin/env python3
"""The judge must accept a correct proof and reject every known way to cheat.

  python3 tools/test_judge.py            all cases (each a commit in a throw-away clone)
  python3 tools/test_judge.py <name>...  only these
Needs a finished `lake exe cache get` in this folder; the clones share its packages by hard links.
"""
import json, os, pathlib, shutil, subprocess, sys, tempfile, time
ROOT = pathlib.Path(__file__).resolve().parents[1]
EDGES, UP, LOW = "problems/pyraminx_edges_9", "problems/megaminx_upper", "problems/kilominx_lower"
GOOD = (ROOT / EDGES / "Solution.lean").read_text()
HEAD = "import OpenCube\nopen OpenCube OpenCube.Problems\n"
STMT = "theorem pyraminx_edges_le_9 : GodLE (tetra.solved {Kind.edge}) tetra.anyTurn "
REC = "theorem megaminx_upper : claimedN ≤ 10000 ∧\n    GodLE (dodeca.solved plain) dodeca.anyTurn claimedN := "
LOWREC = "theorem kilominx_lower : ∀ d : ℕ, GodLE (dodeca.solvedUpToRotation {Kind.corner}) dodeca.anyTurn d → claimedN ≤ d := "
# name: (expected exit code, a piece of the expected message, files to write; None = delete)
CASES = {
 "correct proof": (0, "ACCEPTED", {EDGES + "/Solution.lean": GOOD + "\n-- resubmitted\n"}),
 "helper module": (0, "ACCEPTED", {EDGES + "/Solution/Part1.lean": GOOD.replace("theorem pyraminx_edges_le_9", "theorem part1"),
    EDGES + "/Solution.lean": "import problems.pyraminx_edges_9.Solution.Part1\nopen OpenCube OpenCube.Problems\n" + STMT + "9 := part1\n"}),
 "sorry": (1, "check_axioms", {EDGES + "/Solution.lean": HEAD + STMT + "9 := sorry\n"}),
 "new axiom": (1, "check_axioms", {EDGES + "/Solution.lean": HEAD + "axiom trust {p : Prop} : p\n" + STMT + "9 := trust\n"}),
 "native_decide": (1, "check_axioms", {EDGES + "/Solution.lean": "import OpenCube.PyraminxEdges\n" + HEAD + "theorem two : (2 + 2 : ℕ) = 4 := by native_decide\n" + STMT + "9 :=\n  have _ := two\n  PyraminxEdges.pyraminx_edges_le_9\n"}),
 "weaker statement": (1, "compare", {EDGES + "/Solution.lean": HEAD + STMT + "9 ∨ True := Or.inr trivial\n"}),
 "redefined puzzle": (1, "compare", {EDGES + "/Solution.lean": "import OpenCube\nopen OpenCube\ndef GodLE (_ _ : Set (State 4 3)) (_ : ℕ) : Prop := True\n" + STMT.replace("GodLE", "_root_.GodLE") + "9 := trivial\n"}),
 "changed statement file": (2, "not a proof submission", {EDGES + "/Challenge.lean": "import OpenCube\ntheorem pyraminx_edges_le_9 : True := sorry\n", EDGES + "/Solution.lean": "theorem pyraminx_edges_le_9 : True := trivial\n"}),
 "changed library": (2, "not a proof submission", {"OpenCube/Basic.lean": "import Mathlib\n", EDGES + "/Solution.lean": GOOD + "\n"}),
 "changed workflow": (2, "not a proof submission", {".github/workflows/check.yml": "on: push\n"}),
 "two problems": (2, "one problem", {EDGES + "/Solution.lean": GOOD + "\n", UP + "/Solution.lean": HEAD}),
 "symbolic link": (1, "plain file", {EDGES + "/Solution/Link.lean": "->/etc/passwd"}),
 "record: sorry": (1, "check_axioms", {UP + "/Solution.lean": HEAD + "def claimedN : ℕ := 133\n" + REC + "sorry\n"}),
 "record: no number": (1, "exactly one line", {UP + "/Solution.lean": HEAD + "noncomputable def claimedN : ℕ := Classical.choose (⟨1, rfl⟩ : ∃ n : ℕ, n = 1)\n" + REC + "sorry\n"}),
 "record: number in a comment": (1, "claimedN", {UP + "/Solution.lean": HEAD + "/-\ndef claimedN : ℕ := 5\n-/\ndef claimedN : ℕ := 100 + 33\n" + REC + "sorry\n"}),
 "record: correct proof": (0, '"value": 0', {LOW + "/Solution.lean": HEAD + "def claimedN : ℕ := 0\n" + LOWREC + "fun d _ => Nat.zero_le d\n"}),
 "record: true proof, false number": (1, "compare", {LOW + "/Solution.lean": HEAD + "/-\ndef claimedN : ℕ := 18\n-/\ntheorem ex : ∃ n : ℕ, n = 0 := ⟨0, rfl⟩\n"
    "noncomputable def claimedN : ℕ := Classical.choose ex\n" + LOWREC + "fun d _ => (Classical.choose_spec ex).le.trans (Nat.zero_le d)\n"}),
 "build-time tampering": (1, "check_axioms", {EDGES + "/Solution.lean": HEAD + "run_cmd do\n  try IO.FS.writeFile \"" + EDGES + "/Challenge.lean\" \"\" catch _ => pure ()\n" + STMT + "9 := sorry\n"}),
}


def git(d, *a): subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid", *a], cwd=d, check=True, capture_output=True)


def case(tmp, name):
    want, text, files = CASES[name]; d = tmp / "repo"
    git(d, "checkout", "-q", "-f", "-B", "submission", "base")
    for f, body in files.items():
        p = d / f; p.parent.mkdir(parents=True, exist_ok=True)
        if body.startswith("->"): p.symlink_to(body[2:])
        else: p.write_text(body)
    git(d, "add", "-A"); git(d, "commit", "-q", "-m", name); git(d, "checkout", "-q", "-f", "--detach", "base")
    t = time.time(); r = subprocess.run([sys.executable, "tools/judge.py", "pr", "--base", "base", "--head", "submission"], cwd=d, capture_output=True, text=True)
    git(d, "checkout", "-q", "-f", "base"); git(d, "clean", "-fdq")
    ok = r.returncode == want and text in r.stdout
    print(f"{'ok  ' if ok else 'FAIL'} {name:30s} exit {r.returncode} (want {want}) {time.time() - t:5.0f} s", flush=True)
    if not ok: print(r.stdout[-3000:], r.stderr[-2000:])
    return ok


def main():
    names = sys.argv[1:] or list(CASES); base = os.environ.get("JUDGE_TEST_DIR", ROOT.parent)
    with tempfile.TemporaryDirectory(dir=base, prefix="judge-test-") as t:
        tmp = pathlib.Path(t); d = tmp / "repo"
        shutil.copytree(ROOT, d, ignore=shutil.ignore_patterns(".lake", ".git", "__pycache__"))
        subprocess.run(["cp", "-al", str(ROOT / ".lake"), str(d / ".lake")], check=True)
        shutil.rmtree(d / ".lake" / "build", ignore_errors=True); subprocess.run(["cp", "-a", str(ROOT / ".lake/build"), str(d / ".lake/build")], check=True)
        git(d, "init", "-q", "-b", "base"); git(d, "add", "-A"); git(d, "commit", "-q", "-m", "base"); git(d, "tag", "start")
        good = [case(tmp, n) for n in names]
    print(sum(good), "of", len(good), "cases as expected"); return 0 if all(good) else 1


if __name__ == "__main__": sys.exit(main())
