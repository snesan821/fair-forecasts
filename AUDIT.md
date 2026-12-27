# What was checked

Sri Nesan · 27 December 2026

| Claim | Evidence | Boundary |
|---|---|---|
| Theorem 1, failure for every $q\ge3/2$ | [Hand proof](paper.pdf#page=5), [complete Lean proof](lean/Endpoint.lean), exhaustive allocation counts through nine goods | Neoh and Teh's impossibility. Lean quantifies over deterministic causal rules. The paper explains the pathwise extension to random outputs. |
| Theorem 1, positive direction | [Sections 2–3](paper.pdf#page=2), [complete Lean proof](lean/Theorem.lean), exact online plays | Full causal existence and the individual guarantee. Complexity is by hand. |
| Theorem 2 | [Sections 5–6](paper.pdf#page=5), interpolation and constants checked for $4\le n\le100$ | The proof for all sizes is by hand. |
| Theorem 3 | [Sections 7–8](paper.pdf#page=9) with the finite calculation in [verify.py](verify.py) | The universal reduction to boxes and the three regroupings are by hand. The proof uses the exact enumeration. A second program with a different search order gave the same three cases. |
| Propositions 1, 2 and 3 | [Section 9](paper.pdf#page=12), exact examples in the verifier | The limits are proved by hand for specific cuts and picking simulations. They do not bound all rules. |
| Lemma 5 | [The ordered scan](paper.pdf#page=14), all outside positions on 1,920 small inputs | The bound holds with ties. Simultaneous attainment uses strictly decreasing forecasts in all rows. |
| Artifact | Tectonic compilation, PDF text and page checks, Python 3.9 execution, serial Lean compilation | No remote build, publication or human referee. |

## From the printed question to the formal statement

[Neoh and Teh, 25 October 2026, v1](https://arxiv.org/abs/2610.34625) is the reference throughout. The paper was opened on 27 December 2026. Page numbers below are printed page numbers.

| Source | Reading in this project |
|---|---|
| [Page 5, Section 2 and Definition 2.1](https://arxiv.org/pdf/2610.34625#page=5) | All values are nonnegative and additive. An adaptive adversary observes earlier decisions. Any removed good includes a zero. Each observer may use a different partition, with empty parts allowed. |
| [Page 6, Lemma 2.2](https://arxiv.org/pdf/2610.34625#page=6) | The simulated turns improve each received list in sorted order, with reverse domination on the complement. |
| [Pages 12–13, Section 6.1](https://arxiv.org/pdf/2610.34625#page=12) | Predictions give length, without revealing true totals or item labels. Exact forecasts require EEFX. Overestimation is measured by sorted ranks. We use the overestimate instantiation rule on page 13. |
| [Pages 13–14, Theorems 6.1 and 6.2](https://arxiv.org/pdf/2610.34625#page=14) | The known sufficient interval for $n\ge3$ ends at $1+1/(2n-3)$, excluded. Failure at $3/2$ is prior work. Page 14 asks for the exact threshold. |
| [Pages 35–37, Section G.6](https://arxiv.org/pdf/2610.34625#page=36) | The geometric prefix and the two endings come from the published proof. Our three-person specialization needs only parity for a single forced subset sum. |

In Lean, `Rule.run` is a function on a complete stream. The field `causal` requires equal choices at any arrival on two streams identical up to and including that arrival. `Promise` pairs every predicted entry to a distinct true entry between the bounds. Sorting supplies such a permutation. Conversely count entries above every threshold in the two paired lists to get both sorted inequalities. `EEFX` labels outside goods by $n-1$ possible part indices and erases each tested good. A label with no goods imposes no condition. The model allows a zero length too. The proof constructs lengths at least four, so the inclusion of the empty input is immaterial.

`Forecast.endpoint` takes any rule satisfying `Consistent`, any real $q\ge3/2$ and positive $\alpha$, and proves the negation of `Guarantees`. In `empty_prefix` the proof works for arbitrary stream length $h+1$ with $h\ge2$. In `noise_failure` there are at least three prefix goods. The final quantifiers in `Forecast.impossible` exclude existence of both a consistent rule and a positive factor. The formal argument includes the choice of length depending on the factor.

## How the positive Lean proof fits together

[Theorem.lean](lean/Theorem.lean) states both final results on the definitions in [Endpoint.lean](lean/Endpoint.lean). `Forecast.three_person` puts the existential rule before the budget, allows arbitrary rows for the other people, and separately gives exact EEFX to any exact row. `Forecast.threshold` is the common-budget equivalence. Neither theorem takes an allocation lemma or a matching property as a hypothesis.

| File | What the proof supplies |
|---|---|
| [Selection](lean/Selection.lean) | The two-score estimate, protected rank and two selection inequalities. |
| [Online](lean/Online.lean) | Greedy matching preserves all remaining threshold counts. The first eligible turn can take the good while preserving future benchmarks. Induction on the remaining arrivals constructs a causal strategy, gives outside domination and builds an injection by greedy matching. |
| [Bridge](lean/Bridge.lean) | The outside injection transports both deletion witnesses and capped scores. Exactness and the positive theorem follow from the ordered allocation property `Offline`. |
| [Cuts](lean/Cuts.lean) | The ordered LPT partitions by induction, their loads before the last item, proportionality, every initial divider bin, and the large-singleton case. |
| [Trials](lean/Trials.lean) | Direct returns, two disjoint set-asides, both selection branches, the common favorite, rescaling and the unconditional proof `offline_three` of `Offline`. |

The Lean rule is an existence proof using classical choice. It permits arbitrary tie choices when harmless and arbitrary fallback on an infeasible observed value. The paper fixes these choices to describe a deterministic implementation. Lean checks the guarantees and causality. It does not check the Python implementation or running time.

## Reproduction

The files pin [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) and [Mathlib commit d13f23b7](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612), checked against the installed copies on 27 December 2026. With matching compiled packages already available, from the root run

```sh
lean/check.sh /path/to/.lake/packages
python3.9 verify.py
tectonic -X compile paper.tex
```

The Lean script uses one worker, nice level 15 and a 7 GiB address-space ceiling. It does not fetch, rebuild or update Mathlib. The tested path used the compiler directly. No fresh Lake dependency installation was tested. Axiom output for both three-person theorems contains only `propext`, `Classical.choice` and `Quot.sound`.

[Four.lean](lean/Four.lean) separately evaluates the finite exclusion by count multiplicities, in reverse order, with all pairs of disjoint prefixes. It proves `Four.verify = true` by `native_decide`. This theorem additionally trusts Lean’s native evaluation axiom. It does not prove that the intervals cover all relevant real inputs or that the remaining cases close. Those arguments are in Sections 7 and 8. Neither three-person theorem imports this module or its native axiom.

The Python program uses integer and fraction comparisons. An unresolved interval at depth 20 raises an error. It visits both closed halves of a split. Expected counts are 138 roots, 2,322 nonempty boxes, 1,230 closed leaves and maximum depth 15. The enumeration has no random component. The later examples use a fixed seed for 3,828 online plays and add ten targeted plays. Both difficult selection branches and one, two and three previous assignments occur in the targeted set. The two-part test never decides an acceptance in these plays, since the score test already passes. That branch rests on the proof and on tests with constructed bundles from the second reading. These tests cannot prove uniformity over lengths.

The test `scan_test` compares the scan with exhaustive choices of outside positions in the sorted true list. It also checks the threshold identity (14) and the promise for the constructed stream. The same lower bound is tested on every full online play. The harmonic checks compare the original two-bin cut with the interval cut at 2, 5, 12, 40 and 200 blocks. They test the finite inequalities. The limit of one half follows from integration of the counts in Proposition 3, independently of those sample sizes.

## Search and review

An AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer to the three-person threshold question. This is a search result with limited coverage. It cannot establish priority. Queries used the public paper title, arXiv ID, author names, “frequency predictions”, “online fair division”, “EEFX” and “overestimates”. The search included recent results, an extended full-text arXiv literature search, and searches limited to PMLR, AAAI, IJCAI, AAMAS, ACM and NeurIPS proceedings sites. No unpublished statement, number from the new results or proof was used in a search.

* [Neoh, Peters and Teh, 6–11 July 2026](https://proceedings.mlr.press/v306/neoh26a.html) introduced the simulation used here. [Neoh and Teh, 25 October 2026](https://arxiv.org/pdf/2610.34625#page=6) give the rank comparison, the direct predecessor to our transfer argument.
* [Tianqi Chen, 16 December 2026](https://arxiv.org/abs/2612.26547) studies predictions of totals or individual item values with two-sided error. Those inputs differ from the one-sided frequency forecasts here.

OpenAI's [GPT-6.3 Astra](https://openai.com/index/introducing-gpt-6-3-astra/) found and wrote the new proofs. The project credits Anthropic's [Claude Opus 5.6](https://www.anthropic.com/claude-opus-5-6-and-sonnet-5-6) with the line-by-line check of the earlier known-bound three-person argument. Both model names were checked against the providers' pages on 27 December 2026. The supplied reader's report dated 27 December explicitly limits its verdict to the known-bound version. There was no separate reader in the session that wrote the paper. Later on 27 December a second session of Claude Opus 5.6 read the proofs of Theorems 2 and 3 and Section 9 by hand and found no error in them. It repeated the finite calculation with its own integer program, and played its own implementation of the rule online for four, five and six people. It took the Lean proof of Theorem 1 as given. Sri Nesan ran the project and takes responsibility. No mathematician has refereed the paper.
