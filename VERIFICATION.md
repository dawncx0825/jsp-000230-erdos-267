# Local verification

18 December 2026, Singapore time. Lean 4.31.0 on macOS arm64. The project build directory was empty at the start. The nine dependencies in the Lake manifest were cached locally and their revisions were checked against the manifest. All 13 project modules were built from the sources in this repository. See the [fresh checkout instructions](README.md#reproduce-from-a-fresh-checkout).

[Audit.lean](Audit.lean) restates the [reference type](https://github.com/google-deepmind/formal-conjectures/blob/3a6005d74abb1d3a8ec76a1a302c782f7d92b0c9/FormalConjectures/ErdosProblems/267.lean#L36-L39) as an example proved directly by `JSP230.erdos_267`. It prints the transitive axiom dependencies and checks that the proof term uses the main local results in the series, lattice, sieve, propagation and descent arguments.

```sh
lean --version
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker JSP230
```

```text
Lean (version 4.31.0, arm64-apple-darwin24.6.0, commit 68218e876d2a38b1985b8590fff244a83c321783, Release)
✔ [2747/2760] Built JSP230.Sieve (2.5s)
✔ [2748/2760] Built JSP230.Digits (3.8s)
✔ [2749/2760] Built JSP230.Primes (5.0s)
✔ [2750/2760] Built JSP230.Series (5.0s)
✔ [2751/2760] Built JSP230.Bounds (3.4s)
✔ [2752/2760] Built JSP230.Lattice (4.1s)
✔ [2753/2760] Built JSP230.Ray (4.2s)
✔ [2754/2760] Built JSP230.Rigidity (5.6s)
✔ [2755/2760] Built JSP230.Scale (10s)
✔ [2756/2760] Built JSP230.Records (3.4s)
✔ [2757/2760] Built JSP230.Dyadic (5.6s)
✔ [2758/2760] Built JSP230.Descent (4.5s)
✔ [2759/2760] Built JSP230 (3.7s)
Build completed successfully (2760 jobs).
JSP230.erdos_267 (n : ℕ → ℕ) (c : ℚ) (hc : 1 < c) (mono : StrictMono n) (ratio : ∀ (k : ℕ), c ≤ ↑(n (k + 1)) / ↑(n k)) :
  Irrational (∑' (k : ℕ), 1 / ↑(Nat.fib (n k)))
'JSP230.negative_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP230.gap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP230.real_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP230.erdos_267' depends on axioms: [propext, Classical.choice, Quot.sound]
Proof graph checked from the series expansion through the odd-part descent.
LeanChecker exit 0
```

The last line records the process exit status. LeanChecker replays the compiled declarations using Lean's kernel. These checks concern the formal statements in the repository. They do not establish priority or constitute external mathematical review.
