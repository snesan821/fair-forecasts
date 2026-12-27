# Questions and verdicts

## The published question

On [page 14 of Neoh and Teh, 25 October 2026](https://arxiv.org/pdf/2610.34625#page=14), Section 6.2 asks for the exact overestimate threshold for a positive EEFX approximation under consistency. The prior sufficient interval is $q<1+1/(2n-3)$ and [Theorem 6.2 on page 13](https://arxiv.org/pdf/2610.34625#page=13) rules out $3/2$ even with a known error bound. At fixed $n,q$ the factor must work for every length and valuation. The forecast is a multiset per person. See [AUDIT.md](AUDIT.md) for the comparison to the printed definitions.

| Question | Verdict | Evidence |
|---|---|---|
| Three people, exact threshold | **Settled** at $3/2$, excluded | [Theorem 1](paper.pdf#page=2), Sections 2–4. The upper bound belongs to Neoh and Teh. |
| Must the rule be told a bound for three? | **Settled**. No | Two candidate cuts, the rank-two comparison and the common cap in Section 3. |
| Four people, largest possible error | **Tried, improved, open** | Theorem 3 gives $33/25$ inclusive. Failure is known at $3/2$. |
| Can unrestricted regrouping of previous rejections protect the standard two-bin cut at $4/3$? | **Settled for that inference**. No | Proposition 1. Both rejected bundles fail every EEFX witness. The proof does not force every rule to make those assignments. |
| Can we compute the worst value for prescribed turns? | **Settled** for strict rows | Lemma 5. A single scan computes the minimum, attained at the same time as all maximal outside values. For ties we prove only the lower bound. |
| Does changing the last cut help on the harmonic example? | **Settled** | Proposition 3. With earlier assignments fixed, an interval cut attains the optimal limiting factor $1/2$ in the picking simulation. |
| Does trying up to four earlier assignments give the missing bound? | **Tried, open** | The summed cap estimate needs coverage of every small item for one divider. The second light bin may still contain small items. See attempt 12 in [PROOFS.md](PROOFS.md). |
| Does the threshold fall with the number of people? | **Tried, open** for general rules | Theorem 2 and the finite improvement in equation (8). An upper bound for a restricted rule does not settle this. |
| Same question for one full LPT cut on identical forecasts implemented by ordered picking | **Settled**. The threshold falls as $n/(n-1)$, excluded | Proposition 2. The harmonic shift also obstructs any picking rule with a uniform bound on one person's excess turn count in every prefix. |
| Can a fixed positive cutoff in the same four-person enumeration reach $4/3$? | **Dropped** | Equation (6) needs a lowered total strictly below 3 there. The positive cutoff in equation (10) disappears. Proposition 1 supplies a real transfer failure. |
| Can one use a witness with two inexpensive parts without checking rejection? | **Dropped** | The 81-rank control in [verify.py](verify.py) defeats that implication at $33/25$. |
| What about two people, underestimates or ordinary EFX? | **Dropped from scope** | The first was already settled in the printed theorem. The other two change the promise or the fairness test. |

The next question is whether a cut chosen using the scan can protect both remaining people at $4/3$ with different forecast rows, while preserving exact EEFX.
