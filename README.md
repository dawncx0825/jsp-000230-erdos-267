# Two prime parameters for sparse reciprocal Fibonacci sums

**JSP-000230 · Erdős 267**  |  [Paper](paper/Erdos267.pdf) · [LaTeX](paper/Erdos267.tex) · [Lean theorem](JSP230.lean#L70) · [Attribution](ATTRIBUTION.md)

For every strictly increasing sequence of positive indices with a uniform ratio bound greater than one, the sum of the corresponding reciprocal Fibonacci numbers is irrational. The proof works for the full range, including ratios between one and two. It concerns the [main problem](https://www.erdosproblems.com/267). The separate question about indices growing faster than linearly is outside the claim.

## Proof

At the first occurrence of an odd prime power, compare coefficient blocks centered at `at` and `at + Xs`. For each modulus and nonzero offset, two hits in one row and a hit in another would force the modulus to divide a nonzero product smaller than itself. This leaves enough small primes to choose the row and then the multiplier. The resulting isolated discrepancy contradicts the quadratic norm estimate. Consequently all odd parts divide one odd integer L. A shift from x to x(1 + L²) propagates the least odd part at high two-adic levels. Deletion of complete dyadic orbits finishes the proof.

| Paper | Lean file | Main declaration in JSP230 |
| --- | --- | --- |
| Lemma 3 | [Rigidity](JSP230/Rigidity.lean) | `rigidity` |
| Lemma 4 | [Sieve](JSP230/Sieve.lean) | `no_rectangle`, `isolate` |
| Proposition 5 | [Primes](JSP230/Primes.lean), [Scale](JSP230/Scale.lean), [Records](JSP230/Records.lean) | `period_shift`, `scale`, `no_record`, `common_odd_multiple` |
| Proposition 6 | [Dyadic](JSP230/Dyadic.lean) | `double_step`, `extract` |
| Theorem 1 | [Main](JSP230.lean) | `irrational`, `real_gap`, `erdos_267` |

Theorem 2 in the paper also states the quadratic-field classification following from the proof. The audited Lean targets concern Theorem 1. For the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/3a6005d74abb1d3a8ec76a1a302c782f7d92b0c9/FormalConjectures/ErdosProblems/267.lean#L30-L39), the lower bound is rational. The [gap equivalence](JSP230.lean#L42) proves both implications. Division by zero in Lean returns zero and hence violates this bound. Rational density gives the other direction. The first term is indexed by zero. The Fibonacci convention agrees at each positive index.

## Reproduce from a fresh checkout

Use Git, Python 3.10 or later, and elan with [Lean 4.31.0](lean-toolchain). [lake-manifest.json](lake-manifest.json) pins Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` and the transitive packages. Keep this manifest unchanged. Network access is needed for initial setup.

```sh
python3 prepare.py
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[prepare.py](prepare.py) fetches the single external Lean source identified in [ATTRIBUTION.md](ATTRIBUTION.md), checks its SHA-256 and materializes only the indicated sections in the ignored directory `JSP230/Library/`. To use an already downloaded copy, run `python3 prepare.py /path/to/Solution.lean`. Both modes enforce the same hash. Lake checks the resulting source locally. No external proof objects are supplied for those lemmas.

[Audit.lean](Audit.lean) type-checks the main declaration against the reference formula without importing an open statement. It checks the actual dependency graph for both new arguments and rejects the presence of the earlier terminal declarations. The expected axiom lists are

```text
'JSP230.gap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP230.real_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP230.erdos_267' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To typeset the paper use `tectonic paper/Erdos267.tex`. The mathematical argument in the PDF is self-contained apart from standard facts and the cited elementary prime-counting bound.
