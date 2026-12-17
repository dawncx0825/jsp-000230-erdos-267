# Local verification

18 December 2026, Singapore time. Lean 4.31.0, macOS arm64. The build started with an empty project build directory and reused cached dependencies at all nine manifest revisions. The source preparation step used the pinned URL and SHA-256. See the [fresh-checkout instructions](README.md#reproduce-from-a-fresh-checkout) for the cache setup.

The test in [Audit.lean](Audit.lean) restates the [reference](https://github.com/google-deepmind/formal-conjectures/blob/3a6005d74abb1d3a8ec76a1a302c782f7d92b0c9/FormalConjectures/ErdosProblems/267.lean#L36-L39) as an anonymous example and supplies the proof term directly. The output below is from Lean. The last check walks the project-local dependency graph from the named endpoint, checks for the new sieve and propagation results and checks the absence of four previous endpoints in the environment.

```sh
lean --version
python3 prepare.py
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

```text
Lean (version 4.31.0, arm64-apple-darwin24.6.0, commit 68218e876d2a38b1985b8590fff244a83c321783, Release)
✔ [8558/8567] Built JSP230.Sieve (7.6s)
✔ [8559/8567] Built JSP230.Primes (23s)
✔ [8560/8567] Built JSP230.Library.Windows (113s)
✔ [8561/8567] Built JSP230.Rigidity (16s)
✔ [8562/8567] Built JSP230.Library.Deletion (18s)
✔ [8563/8567] Built JSP230.Scale (10s)
✔ [8564/8567] Built JSP230.Records (8.2s)
✔ [8565/8567] Built JSP230.Dyadic (7.2s)
✔ [8566/8567] Built JSP230 (5.9s)
Build completed successfully (8567 jobs).
JSP230.erdos_267 (n : ℕ → ℕ) (c : ℚ) (hc : 1 < c) (mono : StrictMono n) (ratio : ∀ (k : ℕ), c ≤ ↑(n (k + 1)) / ↑(n k)) :
  Irrational (∑' (k : ℕ), 1 / ↑(Nat.fib (n k)))
'JSP230.gap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP230.real_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP230.erdos_267' depends on axioms: [propext, Classical.choice, Quot.sound]
Proof graph checked. Both replacement arguments are used and upstream endpoints are absent.
```

The locally generated modules have the following SHA-256 digests.

```text
beb7fa889fb4266f0f86521048974c2b31dd2961192184614be6446ee9286507  JSP230/Library/Deletion.lean
650c261b038144d4f749fda7282fa8d4f68c9da4310eeff51701940f19221304  JSP230/Library/Windows.lean
```
