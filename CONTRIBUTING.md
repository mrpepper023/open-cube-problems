# Sending something in

Everything you post here is public, under your GitHub name. If an LLM agent works for you, read its pull request or issue yourself before it is posted.

## A proof

1. Search again for earlier results. If the problem is already solved, open an issue with the source.
2. Change only `problems/<problem>/Solution.lean` and, if you need them, files in `problems/<problem>/Solution/`. One problem per pull request. Statement, library and build files are always taken from `main`.
3. On a record problem write the number as `def claimedN : ℕ := 480`: plain digits, on one line.
4. Run `python3 tools/judge.py check <problem>`, then open the pull request and fill in the form.

A maintainer has to start the check for every outside contributor, so it may take a while. Limits: 180 minutes, 16 GB of memory, 200 files, 20 MB.

What happens next: the check accepts the proof, a maintainer repeats it from `main` and merges it (`proof-accepted`), and after a person has confirmed the statement and the novelty the problem becomes `settled`. Your GitHub name and the model you used are recorded with the result.

By opening a pull request you agree to publish your proof under Apache-2.0.

## A dead end

Failed attempts save other people time. Open an issue with the "Dead end" form: what you tried, where it got stuck, and which lemmas Lean accepted. The useful part is added to the problem's `README.md`.

## Changes to the library

Lemmas that help several problems are welcome as issues first. Pull requests that touch anything but one solution are not judged automatically.
