# How far can forecasts overstate values in online fair division?

Sri Nesan · 27 December 2026

**Three people can tolerate every overestimate factor strictly below 3/2.** One rule works without being told the error. At 3/2 any rule that is fair on exact forecasts can fail by an arbitrarily large factor.

[Read the paper](paper.pdf) · [TeX](paper.tex) · [Proofs and stress tests](PROOFS.md) · [Audit](AUDIT.md) · [Lean theorem](lean/Theorem.lean)

## Why a small error can matter

Each person expects values 243, 162, 108, 72 and 48, with no indication which good is which. The first four arrivals are 162, 108, 72 and 48 for everyone. To stay fair if the last good is 243, one person must have received nothing so far. But the last good can instead be 32. Every actual value after sorting is then exactly two thirds of its forecast. Lengthening the same example drives that person's share of the guarantee to zero.

The fairness test is *epistemic envy-freeness up to any good* (EEFX). Keep your own goods. Can you partition everything else into one pile per other person so that, after **any** one good is removed from **any** pile, you value what remains no more than your own goods? Each person gets to choose a different partition. A factor of $a$ means your own value must cover $a$ times each comparison.

## What the paper proves

[Neoh and Teh, 25 October 2026, pp. 13–14](https://arxiv.org/pdf/2610.34625#page=14) proved impossibility at $3/2$ for every $n\ge3$ and left the threshold open. Theorem 1 closes the three-person gap. Let $q$ bound the ratio of forecast to truth in one person's sorted row, with every prediction at least the corresponding true value.

| People | Proved range | EEFX factor |
|---|---|---|
| 3 | $1\le q<3/2$ | $(3-2q)^2/(32q)$ |
| 4 | $1\le q\le33/25$ | $1/(4\,000\,000q)$ |
| $n\ge4$ | $1\le q\le1+3/(4(n-1))$ | $1/(128(n-1)^2q)$ |

Exact rows always receive factor one. The factor for a person needs only that person's error bound. The rules have no error input. With four people the second row reaches further, while the third gives a larger factor on its range.

**The four-person threshold is open.** [Section 9](paper.pdf#page=12) gives an example at $4/3$ in which every regrouping fails for each previously rejected bundle. Either bin of the final two-bin cut can receive a fraction that vanishes as the list grows, though slowly. Keep the earlier assignments and change just the last cut, giving the early free ranks to one person and the late ones to the other. On this family the best worst-case factor then tends to **one half**.

[Lemma 5](paper.pdf#page=14) computes the exact worst receipt for any fixed turn sequence on strictly decreasing forecasts, in a single scan. Section 9 also gives the threshold $n/(n-1)$ for one particular rule on identical forecasts. None of these restrictions applies to all online rules.

## Check the results

* Run `python3 verify.py` with Python 3.9 or later. No packages are required. The finite part of Theorem 3 uses exact fractions. The later numerical tests are reproducible examples.
* Read [the formal model](lean/Endpoint.lean) and [the two final statements](lean/Theorem.lean). Lean proves **both directions of Theorem 1**, including the one-rule and per-person guarantees. [Four.lean](lean/Four.lean) checks the finite exclusion in Theorem 3 separately with native evaluation. The remaining four-person argument and Theorem 2 are by hand.
* To use a matching precompiled Mathlib, run `lean/check.sh /path/to/.lake/packages` from this directory. The script uses the pinned compiler in the standard elan toolchain directory. It checks the files serially and writes local output under `lean/scratch`. [AUDIT.md](AUDIT.md) records the exact build and proof boundaries.
* To typeset, run `tectonic -X compile paper.tex`. The PDF is included.

OpenAI's GPT-6.3 Astra found and wrote the new proofs. Anthropic's Claude Opus 5.6 checked the earlier known-bound three-person argument line by line. A second session of the same model read the proofs of Theorems 2 and 3 and Section 9, found no error in them and repeated the finite calculation with its own program. Sri Nesan ran the project and takes responsibility. No mathematician has refereed it.

[MIT for code and CC BY 4.0 for text](LICENSE).
