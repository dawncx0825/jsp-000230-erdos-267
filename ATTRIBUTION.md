# Contributions and prior work

[Xiru An](https://github.com/dawncx0825) initiated and directed this project. OpenAI Codex developed the alternative arguments, implemented the Lean modules, prepared the paper and ran the local checks. The work is submitted as a human–AI collaboration.

## Mathematical contribution

The two-prime isolation lemma bounds the odd parts by testing a first occurrence of an odd prime power. An adjacent-level comparison then propagates the least odd part. Deleting the resulting orbit raises the eventual lower bound for the odd parts, which gives a descent. See Lemma 4, Propositions 5–6 and the final proof in the [paper](paper/Erdos267.pdf).

Badea treated ratios at least two. Colin Snyder (Star Fleet Math, with GPT-5.6) [reported a full solution on 15 July 2026](https://www.erdosproblems.com/forum/thread/267/proof-claims#proof-claim-29). We learned the signed expansion and norm approach from that work. The contribution here is an alternative proof and its implementation. We do not claim priority for solving the problem.

## Formalization

The selected version contains all problem-specific declarations in [JSP230](JSP230/) and [JSP230.lean](JSP230.lean). The series, integer recurrence, norm estimate, orbit sum and descent are proved locally from Mathlib. This version uses no external problem-specific source or generated proof modules. The [audit](Audit.lean) checks the target type and traces the main proof through these arguments. Independent review is pending.
