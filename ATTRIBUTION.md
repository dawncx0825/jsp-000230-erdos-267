# Contributions and prior work

Xiru An ([dawncx0825](https://github.com/dawncx0825)) initiated and directed this project. OpenAI Codex developed the new arithmetic arguments, implemented the new Lean modules, prepared the manuscript and performed the local checks. These checks do not constitute independent peer review.

## Earlier solution

Colin Snyder of Star Fleet Math, with GPT-5.6, [posted a full proof claim on 15 July 2026](https://www.erdosproblems.com/forum/thread/267/proof-claims#proof-claim-29). See the [project](https://www.starfleetmath.com/solutions/688c4c2a-dc90-40b1-9501-c82eeb3a42e5), [archived attribution](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/README.md) and [Formal Conjectures link](https://github.com/google-deepmind/formal-conjectures/blob/3a6005d74abb1d3a8ec76a1a302c782f7d92b0c9/FormalConjectures/ErdosProblems/267.lean#L36). The starting Lean files reviewed for this project matched that public archive. We claim no authorship of those files, no priority over Snyder and no right to register his repository. Badea's earlier result for ratios at least two is cited in the paper.

## This proof

The central argument here uses a two-parameter divisibility identity, a first occurrence of an odd prime power and propagation of a minimal odd part through adjacent dyadic levels. See Lemma 4 and Propositions 5 and 6 of the paper. The Lean code in namespace `JSP230` implements these arguments, derives uniform window bounds, iterates extraction and proves the equivalence of the two ratio conventions. The scope of our originality statement is this alternative argument and its implementation. We make no assertion that each auxiliary observation is historically new.

## External Lean dependency

[Archived Solution.lean](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-267/Research/Solution.lean) by Colin Snyder / Star Fleet Math, previously hosted by Will Blair, is identified by Git blob `fb711fe9f38650ac263fc6ac6c2b57d1cafc74bc` and SHA-256 `68cdf6d9873bfac243e4501c95d7b73dd0072f31b0c4610dc224ac09349aee02`. The host's [notice](https://github.com/williamjblair/lean-proofs/blob/main/NOTICE) distinguishes the Star Fleet material from the host's MIT license. The external code is neither vendored nor relicensed here.

[prepare.py](prepare.py) specifies every included interval, in the original namespace `Research`.

* Windows uses the Fibonacci estimates, collected Lambert coefficients, pair lattice, norm obstruction and elementary growth lemmas. The key estimate is [selected_sandwiched_mismatch_pair_obstruction](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-267/Research/Solution.lean#L13830-L13863).
* Deletion uses complement enumeration, dyadic summation, packing, disjoint deletion and [the finite-remainder theorem](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-267/Research/Solution.lean#L15737-L15972).

The earlier high-order extraction theorem, bounded-order contradiction and final result are excluded. Mathlib supplies the other library results, including [Chebyshev.pi_ge](https://github.com/leanprover-community/mathlib4/blob/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f/Mathlib/NumberTheory/Chebyshev.lean#L657).
