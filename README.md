# Two prime parameters for sparse reciprocal Fibonacci sums

**JSP-000230 · Erdős 267**  |  [Paper](paper/Erdos267.pdf) · [LaTeX](paper/Erdos267.tex) · [Lean theorem](JSP230.lean#L56) · [Attribution](ATTRIBUTION.md)

For every strictly increasing sequence of positive indices with a uniform ratio bound greater than one, the sum of the corresponding reciprocal Fibonacci numbers is irrational. The proof works for the full range, including ratios between one and two. It concerns the [main problem](https://www.erdosproblems.com/267). The separate question about indices growing faster than linearly is outside the claim.

## Proof

At the first occurrence of an odd prime power, compare coefficient blocks centered at `at` and `at + Xs`. For each modulus and nonzero offset, two hits in one row and a hit in another would force the modulus to divide a nonzero product smaller than itself. This leaves enough small primes to choose the row and then the multiplier. The resulting isolated discrepancy contradicts the quadratic norm estimate. Consequently all odd parts divide one odd integer L. A shift from x to x(1 + L²) propagates the least odd part at high two-adic levels. After deleting this orbit, every sufficiently large remaining index has strictly larger odd part. This descent must stop because all odd parts are at most L.

| Paper | Lean file | Main declaration in JSP230 |
| --- | --- | --- |
| Series | [Digits](JSP230/Digits.lean), [Series](JSP230/Series.lean), [Bounds](JSP230/Bounds.lean) | `row`, `array`, `tail_bound` |
| Lemma 3 | [Lattice](JSP230/Lattice.lean), [Rigidity](JSP230/Rigidity.lean) | `walk`, `norm_min`, `rigidity` |
| Lemma 4 | [Sieve](JSP230/Sieve.lean) | `no_rectangle`, `isolate` |
| Proposition 5 | [Primes](JSP230/Primes.lean), [Scale](JSP230/Scale.lean), [Records](JSP230/Records.lean) | `period_shift`, `scale`, `no_record`, `common_odd_multiple` |
| Proposition 6 | [Dyadic](JSP230/Dyadic.lean) | `double_step`, `extract` |
| Orbit sum and deletion | [Ray](JSP230/Ray.lean), [Descent](JSP230/Descent.lean) | `ray_sum`, `remove_ray`, `descend` |
| Theorem 1 | [Main](JSP230.lean) | `negative_radical`, `irrational`, `real_gap`, `erdos_267` |

Theorem 2 in the paper also states the quadratic-field classification following from the proof. Lean proves Theorem 1 and the strict negativity of the radical coefficient when the sum belongs to the quadratic field. The full classification remains a paper result. For the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/3a6005d74abb1d3a8ec76a1a302c782f7d92b0c9/FormalConjectures/ErdosProblems/267.lean#L30-L39), the lower bound is rational. The [gap equivalence](JSP230.lean#L28) proves both implications. Division by zero in Lean returns zero and hence violates this bound. Rational density gives the other direction. The first term is indexed by zero. The Fibonacci convention agrees at each positive index.

## Reproduce from a fresh checkout

Use Git and elan with [Lean 4.31.0](lean-toolchain). [lake-manifest.json](lake-manifest.json) pins Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` and the transitive packages. Keep this manifest unchanged. Network access is needed for initial setup.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The project depends directly on Mathlib alone. All problem-specific code is tracked in this repository. To replay the compiled project declarations, run `lake env leanchecker JSP230`.

[Verification log](VERIFICATION.md) · [Prior work and contributions](ATTRIBUTION.md)
