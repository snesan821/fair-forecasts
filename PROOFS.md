# Proofs and attempts to break them

This is a complete Markdown edition of the arguments in [the paper](paper.pdf). Section and equation numbers agree with [the TeX source](paper.tex). The checks and attempted counterexamples come first. Run [verify.py](verify.py) for the exact finite calculation and the small cases, and see [AUDIT.md](AUDIT.md) for the Lean proof boundaries.

* The three-person threshold uses Sections 1–4. Lean proves [both directions](lean/Theorem.lean).
* The general guarantee uses Sections 2, 5 and 6. Four people use the same matching and path lemma, then Sections 7 and 8 and the finite program.
* Section 9 proves the obstruction at four thirds, the restricted threshold, the exact scan and the optimal interval repair on that example. Section 10 proves the running time.

## Attempts to break the proofs

1. **Ties and zeros.** An item exactly at a cap has zero cost. A zero added to a heavy part still has to pass the deletion test. The code uses the minimum over all entries including zero. In the large-first-item branch, the first item can be smaller than the eventual residual bundle in the cutter's own row. It costs at most $(q-1)V$ at cap $V$, which the proof includes.
2. **The order of the quantifiers.** Maximizing a score using the actual $q$ would not provide a single rule. The decisions in Section 3 use only the forecast and $3/2$. The final case split with $\delta$ is made after that choice. The two targeted profiles in the verifier separately enter the rank and cap branches.
3. **Could a known bound help at the endpoint?** Both completions have the same announced error budget and length. The prefix cannot depend on which continuation is chosen. The verifier exhausts all allocations for $h=3,\ldots,8$. There are 6, 6, 18, 24, 36 and 36 exact EEFX allocations respectively, all leaving the final recipient empty before the last good.
4. **One earlier rejection.** The average of the new cut exceeds 1. Replacing $bM-T$ by $b(M-1)$ as a lower bound would be wrong. The proof uses both the minimum and the assigned value to lower-bound $M$. The two disjoint options come from the actual matching. An arbitrary pair of rejected bundles would not suffice.
5. **Multiple assignments.** The largest rejected bundle must be tested again with the full current partition. Ignoring it after assignment would invalidate the price comparison. The catalogue in the verifier retains past assignments at every node.
6. **Sorting path terms.** Extending a path can increase both prefix sums. Subtracting unrelated upper bounds would be invalid. The first step compares middle order statistics coordinate by coordinate and the subtraction uses only the extended list. A second issue is that a singleton may exceed 1 in the original row. Its lowered value is at most $1/Q$.
7. **The finite calculation.** Truncating by count can lose heads that occur in the two-bin cut. The zero in B is an actual surviving case. Dropping all zero counts would incorrectly remove it. Also $p_f$ need not be close to $u_f$. Only reductions away from $f$ have the bound $u_f-t$. The merge never applies that upper bound to $f$. Every regrouping is in the observer's original ordered row. The lowered row alone cannot establish EEFX.
8. **Regrouping.** Equal-valued items could disrupt the simulation, so the values within every block decrease strictly. One large loss on a row that could never occur in a consistent ordered allocation would also be weak evidence. Here the other two rows take their assigned bundles by proportionality, and the remaining two have EEFX by the displayed cut. The example does not force any particular history of earlier matchings. A rule can change the ordered allocation itself. The test function `obstruction` checks both possible targets through 200 blocks.
9. **Identical predictions.** Equal final sums alone would give no bound on the location of the $j$th outside rank. The second half of each block must be assigned in reverse order because two items strictly exceed any single item of the same block. This restores equal loads at each block boundary, giving the position estimate irrespective of ordering among tied bins. The wider upper bound for any fixed excess $B$ concerns only rank picking with the Section 2 simulation. A rule choosing a different turn sequence may put each person far ahead of the average count at some prefix. The verifier checks every bin through 12 blocks for $n=3,\ldots,12$.
10. **Worst receipt.** A pairing of sorted truth with predictions need not be the pairing chosen online. To attain the scan's bound, earlier arrivals take their own outside turns and the remaining demands can arrive in any order. Strict rows matter in the first step. We make no claim that the bound is attained with ties. The verifier compares all possible outside positions in 1,920 cases, including ties and zeros for the inequality.
11. **The change of cut.** The estimate for the harmonic counts breaks below the last forecast. In the proof of Proposition 3 that piece of the integral is bounded by its length times the entire number of goods. At the other end of an interval, the error proportional to its starting rank integrates over a range inversely proportional to that rank. Ignoring either end could lose a term of the same order as the desired guarantee. Both interval cuts are tested at 2, 5, 12, 40 and 200 blocks.
12. **More trials at four.** For a single divider, if at most four candidate bundles cover every item below a common cap, their total capped score at $q<4/3$ is at least $1-3(q-1)$ times their total capped inside value. Each small item contributes inside at least once and costs outside at most three times its value times $q-1$. The missing step is coverage. After a single assignment, two cut bins can be close to the minimum, so deletion need not exclude small items from the second one. Repeating the three-person argument without that step would be invalid. This observation is not used in the theorems.

## 1  The question

Suppose three people expect goods worth $81,54,36,24,16$ to each of them. The first four goods arrive with values $54,36,24,16$. An exact forecast would leave a good worth $81$. But if values may be overstated by a factor $3/2$, a last good worth only $32/3$ is also legal. All five sorted values will then be exactly two thirds of their forecasts. The first four assignments have to serve both endings. We will see why one person must still be empty-handed, and why lengthening this list rules out every fixed positive guarantee.

### Model

We use Neoh and Teh's model [25 October 2026, pp. 5, 12–14](https://arxiv.org/pdf/2610.34625). There are $n\ge2$ people and $m\ge1$ indivisible goods. Values are additive and nonnegative. Each person supplies a multiset of $m$ forecasts. The rule knows the length but need not know true totals. Each arrival reveals all its values and must be assigned immediately and irrevocably. The adversary may observe earlier assignments. Our rules are deterministic. The requirement for random rules applies to every possible output.

Fix one observer. Write $P_1\ge\cdots\ge P_m$ for her predictions and $T_1\ge\cdots\ge T_m$ for her true values after sorting. Her overestimate factor is bounded by $q\ge1$ if

$$
T_j\le P_j\le qT_j\qquad(1\le j\le m).\tag{1}
$$

Ranks need not agree across observers, and the rule never sees the sorted true lists in advance.

Let $v$ be this observer's valuation and $A$ her bundle. For $0\le\alpha\le1$ she has $\alpha$-EEFX if she can partition the complement of $A$ into $n-1$ parts $Y$ so that

$$
v(A)\ \ge\ \alpha v(Y\setminus\{g\})
  \quad\text{for every part }Y\text{ and every }g\in Y.\tag{2}
$$

Zero-valued goods count. Empty parts are allowed. Each observer can choose a different partition. EEFX means $\alpha=1$. A rule is *consistent* if it returns EEFX whenever the predictions are exact. A positive guarantee may depend on $n,q$ and must hold uniformly in the length, values and play.

### The printed question

Neoh and Teh [25 October 2026, Theorems 6.1(ii), 6.2](https://arxiv.org/pdf/2610.34625) give a positive guarantee for $q<1+1/(2n-3)$ and prove impossibility at $3/2$ for $n\ge3$. On page 14, immediately after recalling the sufficient range, they write that “determining the exact threshold is left open.” They settle two people, with threshold 2. We close the gap for three and narrow it for larger groups.

### Theorem 1

For three people a consistent rule with a positive EEFX guarantee exists if and only if $q<3/2$. One rule, given no error bound, guarantees

$$
\frac{(3-2q)^2}{32q}
$$

throughout this range. The negative direction holds even with a known bound.

### Theorem 2

For $n\ge4$, one consistent rule guarantees $1/(128(n-1)^2q)$ for every $1\le q\le 1+3/(4(n-1))$.

### Theorem 3

For four people, one consistent rule guarantees $1/(4\,000\,000q)$ for every $1\le q\le33/25=1.32$.

All three constructions use only the predictions, the group size and the values revealed so far. Each positive bound applies to a person satisfying (1) even if other rows are arbitrary. In fact each exact row enjoys factor one. For fixed $n$ the rules take polynomial time in $m$. Theorem 3 uses a finite calculation with rational numbers. We give all tests and the remaining cases in Sections 7–8. Section 9 gives a limitation of regrouping and an exact threshold $n/(n-1)$ for one natural rule on identical forecasts. The constants emphasize positivity. For errors close to one, the bounds in [25 October 2026](https://arxiv.org/pdf/2610.34625) are much better.

## 2  From predicted ranks to arriving goods

Line up the first predictions of all observers as a fictitious first good, the second predictions as a second good, and so on. This is the *ordered instance*. Assigning these ranks specifies a sequence of turns. The owner of rank $j$ takes turn $j$. For any rank set $S$ write $P(S)=\sum_{j\in S}P_j$ and $V=P(S)$, working throughout in the row of its proposed owner. A *witness* means a partition certifying (2) on predictions with $\alpha=1$.

### Implementing the turns

We use the picking simulation of Neoh, Peters and Teh [6–11 July 2026](https://proceedings.mlr.press/v306/neoh26a.html), the rank comparison of Neoh and Teh [25 October 2026, Lemma 2.2](https://arxiv.org/pdf/2610.34625) and their overestimate matching rule [25 October 2026, p. 13](https://arxiv.org/pdf/2610.34625). In each row match the arrival to the smallest unused prediction at least its observed value. If there is none, use a largest unused prediction. Break ties by rank. For a row satisfying (1) the fallback is never needed. Sorting gives a feasible upper matching on the whole stream. If the planned match is $p$ and the greedy choice is $p'\le p$, the future value planned for $p'$ fits $p$. Exchanging the two preserves feasibility.

Use the matched predictions as the values of the arrival. Align the unused predictions in decreasing order as hypothetical goods. Simulate the remaining turns, each taking a favorite, with ties favoring the arrival and then the earliest hypothetical rank. Give the arrival to its taker and delete just that turn.

The benchmark of a turn in position $j$ is its owner's $j$th largest unused prediction just before matching. Each turn before the taker preferred the $j$th hypothetical good to the arrival, so its benchmark survives. The taker gets at least its benchmark since only $j-1$ goods have been taken. Each later turn moves up one place as one value disappears. Thus the matched predictions received by an observer dominate her assigned ranks $S$ term by term after sorting. Subtracting counts above any threshold from the whole row gives the reverse domination outside. Matching the two outside lists in order transports a witness to the actual outside goods. Every true comparison on the right of (2), before multiplication by $\alpha$, is at most $V$. In an exact row the true and matched values agree item by item by equality of totals. This proves consistency whenever every assigned set has a witness.

### A bound on what the owner receives

The true value of a received good can be far below its matched prediction. Write $s$ for the observer's true total received. At a cap $x\ge0$ put

$$
\begin{aligned}
 C_q(S,x)&=\sum_{i\in S}\min(P_i,x)
  -\sum_{i\notin S}\big(\min(qP_i,x)-\min(P_i,x)\big),\\
 W_q(S)&=\max_{x\ge0} C_q(S,x).
\end{aligned}\tag{3}
$$

It suffices to try zero and the breakpoints $P_i,qP_i$. The score decreases weakly with $q$.

### Lemma 1

Under (1), $qs\ge W_q(S)$. Writing $e=q-1$ we have

$$
 W_q(S)\ge V-eP(S^c),\qquad
 C_q(S,x)\ge \min(V,x)-e\sum_{i\notin S:\,P_i<x} P_i .
$$

If rank one belongs to $S$ and $P_1>qP_2$, then $qs\ge P_1$.

**Proof.** Rewrite (3) as the whole capped row less the outside sum of $\min(qP_i,x)$. Replacing the outside by the matched outside can only increase this difference. By (1) the whole capped row is bounded by the sum of true values multiplied by $q$ and capped at $x$. The outside true terms are covered by the subtracted terms. The remainder is at most $qs$. Take a large cap for the first estimate. For the second, an outside item at least $x$ costs zero, and each other costs at most $eP_i$. Finally the largest true value is at least $P_1/q>P_2$. It can only be matched to rank one, which dominance gives to this observer.
∎

### Cutting into bins

We repeatedly use the longest processing time rule (LPT). Process ranks in order, placing the next item in a lightest bin. Prefer empty bins on ties and then use fixed indices. Each nonempty bin's load before its last item was at most every final load. Its last item is a smallest one. Thus deleting any item leaves at most the minimum final load. Also the previous load is at most the total divided by the number of bins. Consequently a bundle worth at least a $1/n$ fraction of the row always has a witness, by cutting its complement into $n-1$ bins.

## 3  Two trials for three people

Write $\delta=3-2q>0$ for analysis. The rule uses only the fixed value $Q=3/2$. We show that each owner has a witness and $qs\ge\delta^2 V/32$. If $V=0$ the witness alone suffices.

### A large first item

A bundle worth at least a third of the row has $W_q\ge\delta V$ by Lemma 1. If anyone values rank one this much, give it alone to such a person. One remaining person cuts the rest by two-bin LPT and the other takes a favorite. Rank one stands alone in both witnesses. For either observer write $U$ for the other residual bin's value. At cap $V$ the first item costs at most $(q-1)V$, and the own sum is $V$, giving at least $V-(q-1)(V+U)$. If $U-V\le\delta V/2$, this exceeds the required bound for $V>0$. Otherwise this observer was the cutter, and every item of the other bin is worth at least $U-V$ by the deletion property. So is rank one. Cap at $\delta V/2$ to obtain that much at zero outside cost.

### The first cut

Otherwise scale every row to total 3. Each item is below 1. For a bundle worth $V\le1$,

$$
W_q\ge\delta-q(1-V).\tag{4}
$$

Person 1 cuts three bins by LPT. Every bin has a witness. For a bin worth $V<1$, the largest load $M$ is at least $1+(1-V)/2$. This heaviest bin has at least two items. Its last item $x$ is at most the previous load and hence at most $V$. All three loads were at least $M-x$ just before it. With $R$ the total of subsequent items,

$$
3\ge3(M-x)+x+R,\qquad
  W_Q\ge x-R/2\ge 3(1-V)/4 .
$$

Only subsequent items can cost anything at cap $x$. Splitting at $1-V=\delta/3$ and using (4) gives $W_q\ge\delta/4$.

If persons 2 and 3 can take distinct bins worth at least 1 to them, give them those and person 1 the rest. Otherwise each has just one such bin, the same bin $H$. Call the other two $D_1,D_2$.

### The trials

For $i=1,2$, person 2 sets aside $D_i$ and cuts its complement by two-bin LPT into $A_i,B_i$, lighter first. In this row write $d,a,b$ for the values of $D_i,A_i,B_i$ in the current trial. Then $d<1$, $a+b>2$, $b>1$ and $b-a<1$ by deletion, so $a>1/2$.

If $d\ge a$, give $D_i$ to person 2, $H$ to person 3 and the other original bin to person 1. The cut certifies $D_i$. If $x$ is the last item of $B_i$, all later items, of total $R$, went to $A_i$. Thus $x-R\ge b-a$. Since $d>1/2$ and $x<1$,

$$
W_Q(D_i)\ge (x-R)/2\ge (b-a)/2\ge 3(1-d)/2.
$$

Together with (4) this suffices as in the first cut.

Otherwise, using a trial will mean giving $D_i$ to person 1, letting person 3 pick a favorite cut bin and giving the remaining bin to person 2. Person 3 gets more than 1 since $D_i$ was worth less than 1 to her. Either cut bin has a witness for person 2 using $D_i$ and the opposite bin. The heavy bin is worth more than 1. Use this trial at once if $a\ge1$ or rank one is outside $A_i$. Indeed in the latter case with $a<1$, the largest item $u$ satisfies $u\ge b-a>3(1-a)$. At cap $u$ the outside costs at most $(q-1)(3-a-u)\le2(q-1)a$.

### Choosing without the error bound

If neither trial has returned, both have $d<a<1$ and rank one in $A_i$. Rank two is outside each $A_i$, either set aside or placed opposite rank one by LPT. Write $u,v$ for the two top values, $a_i=P(A_i)$ and $r=\min_i(1-a_i)>0$.

*If $v-2u/3\ge r$, use a trial attaining $r$.* At cap $u$ the second item costs at most $u-v$. Hence

$$
 C_q(A_i,u)\ge a_i-(u-v)-(q-1)(3-a_i-v)
  \ge \delta(3-a_i-v)/2\ge\delta/2.
$$

The middle inequality follows by substituting $a_i=1-r$ and the branch condition.

*Otherwise use a trial maximizing $C_Q(A_i,r)$.* In both trials $b-a>3(1-a)\ge3r$. No item below $r$ occurs in either heavy bin. Since $D_1,D_2$ are disjoint, every such item occurs in at least one light bin. Its possible outside charge in the other trial is at most half its inside contribution. Each light bin contributes at least $r$ capped, since $a_i>1/2>r$. Summing (3) over the two trials gives at least $r$, so the chosen score is at least $r/2$.

If $u\le\delta/2$, both deficits are below $u/3$ and (4) suffices. If $r\ge\delta^2/16$, the chosen score suffices. In the remaining case

$$
qv<(2q/3)u+qr<u,
  \qquad qr\le3\delta^2/32<\delta u/3.
$$

Lemma 1 gives $qs\ge u$. This proves the positive half of Theorem 1, since all absolute bounds in the subunit cases apply to $V<1$.

## 4  Why the endpoint fails

Here is the construction of Neoh and Teh [25 October 2026, pp. 35–37](https://arxiv.org/pdf/2610.34625) specialized to three people. We give a parity proof that uses just one subset. Table 1 shows the example from Section 1 scaled by 3 so that all entries are integers.

| Common row | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| Forecast, in rank order | 243 | 162 | 108 | 72 | 48 |
| Exact play, in arrival order | 162 | 108 | 72 | 48 | 243 |
| Noisy play, in arrival order | 162 | 108 | 72 | 48 | 32 |

**Table 1.** One prefix, two legal endings. An exact allocation can give the first and last prefix items to one person ($210$), the middle two to another ($180$) and the last arrival alone to the third. After the change, some two of $162,108,72$ share a witness part for the third person, so her factor is at most $32/72$.

Let $h\ge3$, $r=2/3$ and $d=r^h$. Forecast $1,r,\ldots,r^h$ to everyone and send $r,\ldots,r^h$ first. The prefix total is $T=2-2d$. In the exact ending send 1. Suppose the recipient of 1 also had some prefix item $g$. Call the other two loads $x\le y$. Then $x<1$. In its witness the item 1 must stand alone, since deleting any companion would leave at least 1. Deleting $g$ from the other part gives $x\ge y$. Thus both equal $x<1$.

At least one of these two people lacks the item of value $d$. Delete it in that person's witness to get $2x\ge T-d$. Also $2x\le T-d$ since $g$ is worth at least $d$. But $x=1-3d/2$ gives $3^h x=3^h-3\cdot2^{h-1}$ odd, whereas every prefix item multiplied by $3^h$ is even. This proves that the recipient was empty.

Replace the last item by $r^{h+1}$. The sorted row now equals $r$ times the forecast. Causality leaves the same person empty before this arrival. She receives at most $r^{h+1}$. In any two-part witness, two of $r,r^2,r^3$ share a part, so deleting one leaves at least $r^3$. The factor is at most $r^{h-2}$, which tends to zero. This covers all $q\ge3/2$ and every possible random outcome, completing Theorem 1.

## 5  Finding bundles with two inexpensive outside parts

For more people, scores alone are harder to control. We arrange that whenever a score might be too small, two parts in a witness are inexpensive even *before* deletion. This section gives the allocation procedure for both remaining theorems. We will prove separately why its acceptance tests are safe.

Fix design constants $1<Q<1+1/(n-1)$ and $0<\eta\le1$. Write

$$
 e=Q-1,\qquad \Delta=1-(n-1)e,\qquad
 \beta=\min\{\Delta/(4n),\eta/4\}.
$$

For Theorem 2 take $e=3/(4(n-1))$ and $\eta=1/(64(n-1))$. For Theorem 3 take $Q=33/25$ and $\eta=10^{-6}$. Assume $q\le Q$.

### Removing singletons

While $N\ge2$ people and at least one rank remain, and someone values the first remaining rank at least $1/N$ of her remaining total, give her that rank alone and repeat. This includes a zero row. If the ranks run out, everyone left gets the empty set. If only one person is left, she gets every remaining rank. In both cases the procedure ends. Each removed rank stands alone in each later witness. A person taking a singleton has a witness by proportionality on the current instance and $W_Q\ge\Delta V$ there. The same score lower bound holds in the original row. Indeed a maximizing cap can be chosen at most the largest current prediction, since lowering a higher cap to that value preserves the inside sum and cannot raise outside costs. Earlier singletons cost zero at this cap. This observation applies to all subsequent score tests as well.

Now fix the surviving instance. Scale each remaining row to total $N$. All items are below 1, and there are more than $N$ ranks. Call the first $N$ ranks *leaders*. From now on a bundle set aside by the procedure stays in the universe for all comparisons.

### Acceptance

We describe the tests first with all witnesses available. Section 10 restricts the search. In each row $S$ must have a witness. It passes the *score test* if also $W_Q(S)\ge\beta V$. Every bundle of value at least 1 passes by proportionality. Alternatively $S$ passes the *two-part test* if a witness separates the leaders, one per bundle including $S$, and has two outside parts worth at most $(1+\eta)V$ each. For Theorem 2 these are all the requirements.

For Theorem 3, if $N<4$ the two-part test already implies the score bound, since the surviving outside total is at most $2(1+\eta)V$ when the test applies. If $N=4$, call the two inexpensive parts $I,J$ and the third $H$. When $P(H)>(1+\eta)V$, require one of the following additional conditions.

* (i) In $I$ or $J$, the items strictly preceding the last rank of $H$ have total at least the load of $H$ before that rank.
* (ii) Both $I,J$ have value at most $V$ and both fail the score test as own bundles for this observer. On $S\cup H$ each rank in order went to a currently lighter or tied bin of the pair $S,H$.

These are alternative ways of using a cut. The negative tests in (ii) use only the score and witnesses, without recursion. A bundle is *accepted* if it passes either test.

### Lemma 2

There is an ordered allocation in which every person remaining after the singleton step receives an accepted bundle.

**Proof.** Suppose $d$ bundles have been assigned, each rejected by every remaining person. Let $b=N-d$. A divider, chosen by fixed index among the remaining people, cuts the unassigned ranks by LPT into $b$ bins. The partition consisting of previously assigned bundles and new bins separates leaders. Initially this follows from the empty-bin tie convention. Removing any group of bins preserves exactly as many remaining leaders as bins at the next cut.

We first show how to arrange that the divider accepts all new bins. We will need two options for the first assignment if $d=1$. The matching step below supplies them. Work in the divider's row. Write $a$ for the lightest new load and $M$ for the heaviest.

*No assignment or one assignment.*
When $d=0$ every bin passes the score test. When $d=1$ the assigned value is strictly below $a$. For a common proof take $V<1$ to be a bin value if $d=0$, or the assigned value if $d=1$ and $V\ge a$. A rejected value is below 1. In both cases the remaining parts certify $V$ by the LPT deletion property. Write $T$ for the total being cut.

If $d=0$, then $M\ge1+(1-V)/(N-1)$ and $bM-T\ge1-V$. If $d=1$, then $N=2$ is impossible since $a=2-V>1$. Otherwise

$$
M\ge\frac{N-V-a}{N-2}\ge1+\frac{2(1-V)}{N-2},
  \qquad bM-T\ge1-V .
$$

The heaviest bin has at least two goods because $M>1$. Its last item $x$ is at most $a\le V$. Just before it all $b$ loads were at least $M-x$, hence the total $R$ placed later satisfies

$$
(b-1)x-R\ge bM-T\ge1-V .
$$

All outside items strictly below $x$ are among these later items. The cap $x$ gives at least $(1-V)/(N-1)$, using $e\le1/(N-1)$. The full score gives at least $\Delta-Q(1-V)$. Splitting at $1-V=\Delta/4$ proves the score test in either case. This contradicts rejection when $d=1$.

*At least two assignments.*
If the largest assigned value $V$ were at least $a$, that bundle would pass the two-part test. The other assigned bundles have value at most $V$, and all cut bins have value at most $a$ after deletion. Another assigned bundle and a minimum bin are inexpensive. For four survivors, any heavy part must be a cut bin distinct from that minimum. At the placement of its last rank, the minimum bin already covered its previous load, giving (i). This also explains why a single remaining bin poses no problem. We conclude that all assigned values are strictly below $a$. Now every new bin passes with two assigned bundles as inexpensive parts. For four survivors with a heavy part, the two new bins form the LPT pair in (ii), and the two earlier assignments were rejected.

*Choosing the first assignment.*
Return to $d=1$. Suppose there are two disjoint options for the first assigned bundle, both rejected by the current divider. Try each one. In each trial the assigned value is below $a$. Every bin passes if $b=1$. Otherwise any bin with a different bin worth at most $(1+\eta)$ times its value passes the two-part test, using the assignment and that other bin. In the four-person case a heavy part is a third cut bin, so the other inexpensive cut bin supplies (i).

Thus a failure requires a unique minimum $a<1$ and all other loads strictly above $(1+\eta)a$. The average cut load exceeds 1. Since $M>1$ and its last item is at most $a$, $M\le2a$ and $a>1/2$. Every item of every other new bin exceeds $\eta a$ by deletion. If both trials fail, set $z=\eta/2$. All items below $z$ belong to at least one of the two minimum bins, by disjointness of the assignments. The capped inside sums together are at least $2z$. Each possible outside charge is at most half its corresponding inside contribution. Thus the two scores at $z$ sum to at least $z$. One reaches $\eta/4$, contradicting failure. Retain a successful trial.

*Matching.*
Start with $d=0$. At each cut join people to the new bins they accept. The divider has every edge. Find a maximum matching. If perfect, finish. Otherwise mark unmatched people, then repeatedly mark all neighbors of marked people and the matched partners of marked bins. No unmatched bin can be marked, since the path of first markings to it would augment the matching. The divider is unmarked, since otherwise all bins would be marked. Assign all matched pairs of unmarked people. At least one person leaves and no remaining person accepts any assigned bin.

The only way to reach $d=1$ is to assign just the divider at the first step. Both her matched bin and any unmatched bin are unmarked. Either can go to her, since she accepts both and the remaining people reject both. Fix the next divider before trying these two options. This supplies the required disjoint alternatives. The number of remaining people strictly decreases, proving the lemma.
∎

## 6  A bound for every group size

For a score acceptance, Lemma 1 already gives $qs\ge\beta V$. To treat the two-part test, assume $V>0$ and rescale the full row so $V=1$. Use the original instance, restoring all preprocessed singletons. Each restored singleton brings one of the first $n$ ranks, so the partition separates these ranks. The two inexpensive parts retain their full bounds.

### Lemma 3

Write $h_i$ for the individual predictions in $S$, so $\sum_i h_i=1$. There are nonnegative integer lengths $m_i$ such that the terms

$$
h_i Q^{-1},\ldots,h_i Q^{-m_i}\tag{5}
$$

sorted together, and padded with zeros to the outside length, are coordinatewise at most the ordered outside predictions. For their sum $T$,

$$
1-qs\le eT=1-\sum_i h_iQ^{-m_i}.\tag{6}
$$

**Proof.** Label predictions by the actual goods to which they were matched. The sorted promise gives a permutation $\sigma$ of those goods such that the matched prediction on $g$ is at most $q$ times the true value on $\sigma(g)$. By dominance, associate each $h_i$ with a distinct received good whose matched prediction is at least $h_i$. From it follow $\sigma$ until the next received good, possibly the starting good. The $m_i$ intermediate outside goods are disjoint across paths. By induction the $j$th one has matched prediction at least $h_i Q^{-j}$, since its prediction covers its true value. The endpoint has true value at least $h_iQ^{-m_i}/q$. Every received good is an endpoint once. Summing and then summing the geometric series gives (6).

Each intermediate prediction covers its term. Sorting the lowered values on the entire outside thus gives a list dominated by the matched outside, hence by the ordered outside. We make no assumption about the path to which a rank belongs after sorting.
∎

### The middle positions

Put $k=n-1$ and write $u_1\ge u_2\ge\cdots$ for the lowered list, extending by zeros as needed. Keep the two inexpensive parts intact. In each other part with at least two goods drop the last rank. What remains costs at most 1 by the witness. A singleton already has lowered value at most $1/Q$. Each dropped rank comes after the first $k$ outside ranks since its part has a leader. There are at most $k-2$ drops. Hence

$$
T\le k+2\eta+\sum_{j=k+1}^{2k-2}u_j.\tag{7}
$$

Let $f$ interpolate $f(j)=Q^{-j}$ linearly between consecutive nonnegative integers. Put

$$
a=\frac{k}{2k-2},\qquad
  C=\max_{j=0,\ldots,2k-2}\big(f(aj)-Q^{-j}\big).
$$

We claim $e\sum_{j=k+1}^{2k-2}u_j\le C$. Extend each list in (5) to length at least $2k-2$. This can only increase each order statistic. In the largest $2k-2$ extended terms let path $i$ supply $j_i$ terms, taking initial segments on ties. Their sum multiplied by $e$ is $\sum_i h_i(1-Q^{-j_i})$. To select $k$ terms fractionally, take the first $aj_i$ on each path, allowing a fraction of the last. The weights add to $k$. The largest $k$ terms have at least this much value, since one can move weight to larger entries. The fractional value times $e$ is $\sum_i h_i(1-f(aj_i))$. Subtraction proves the claim since $\sum_i h_i=1$. Both comparisons use the same extended list.

Thus for any such $Q,\eta$ with positive margin the guaranteed factor is

$$
\frac1q\min\left\{\frac{\Delta}{4n},\frac{\eta}{4},
  1-e(k+2\eta)-C\right\}.\tag{8}
$$

For example, testing the finitely many indices with $\eta=10^{-6}$ gives $Q=1.2127$ for five people and $1.1656$ for six.

### An explicit range

Take $e=3/(4k)$, $\eta=1/(64k)$ and $\lambda=e/(4kQ)$. For $1\le j\le2k-2$ write $z=Q^{-j/2}$. We show $f(aj)\le(1-\lambda)z$. For even $j$ move from $j/2$ by $j/(2k-2)\in[1/(k-1),1]$ along a segment with slope $-ze/Q$. For odd $j=2l+1$ the excess at the midpoint is

$$
f(j/2)-z=\tfrac12 Q^{-l}(1-1/\sqrt Q)^2
  \le Q^{-l}e^2/(8Q).
$$

Moving just $1/(2k-2)$ from there stays on the same segment and saves at least $Q^{-l}e/(2kQ)$. Since $e\le1/k$, the net decrease below $z$ is at least $Q^{-l}e/(4kQ)\ge\lambda z$. Further motion only decreases $f$.

Completing the square gives $C\le(1-\lambda)^2/4$, with index zero contributing zero. As $Q\le5/4$,

$$
1-e(k+2\eta)-C\ge\lambda/4-2e\eta
  =\frac{e}{16kQ}-\frac{e}{32k}\ge\frac1{128k^2}.
$$

The other two terms of (8) are at least $1/(128k^2)$ for $k\ge3$. This proves Theorem 2.

## 7  Four people and a finite prefix

For four people the middle sum in (7) has just one term. To go further we will use the rank of the last item in the heavy part. The only finite search in the proof is Lemma 4. Its input consists of the constants below. It requires no bound on the number of arriving goods.

Take $Q=33/25$, $e=.32$, $\eta=10^{-6}$, $\beta=\eta/4$ and

$$
t=.12499,\qquad y=1+t,\qquad
  1-e(3+t+2\eta)>\beta.
$$

By Lemmas 1 and 2 we need only consider a two-part acceptance with $N=4$ and positive own value, again scaled to 1. Write $I,J$ for the inexpensive parts and $H$ for the remaining part. Write $p_i$ for the predictions in *outside order*, starting at 1, and $u_i$ for the lowered list in Lemma 3. For a set of outside indices $F$ write $P(F),U(F)$ for these sums and $E(F)=P(F)-U(F)\ge0$. Write $E$ without argument for the total reduction.

If the lowered total $T$ is at most $3+t+2\eta$, (6) suffices. Suppose henceforth that $T>3+t+2\eta$. Let $f$ be the last outside index of $H$, $x=p_f$ and $w=u_f$. Since $P(I)+P(J)\le2+2\eta$ and $P(H)-x\le1$,

$$
P(H)>y+E,\qquad x>t+E,\qquad U(H)>y+E(I\cup J).\tag{9}
$$

In particular $H$ is heavy and condition (i) or (ii) of Section 5 applies. Subtracting the reduction $x-w$ gives

$$
w>t,\qquad E(\mathrm{all}\setminus\{f\})<w-t,\qquad P(H)-x>y-w .\tag{10}
$$

Thus even if $x$ itself is much larger than $w$, the earlier values are tightly controlled. Each part contains one of the first three outside ranks. Since $U(H)>1$ and a single lowered item is at most $1/Q$, $H$ has at least two items and $f\ge4$.

Keep only the first $f$ lowered terms, using initial segments of the paths in (5) on ties. Keep every head $h_i>t$, including one with no term in that prefix. Let $m_i$ now count its terms through $f$ only. A head of at most $t$ cannot contribute. We have

$$
m_i\ge0,\qquad \sum_i m_i=f,\qquad h_i>tQ^{m_i},\qquad
  \sum_i tQ^{m_i}<1 .\tag{11}
$$

For zero counts the third inequality follows from the rule for retaining heads. For positive counts it follows from $w>t$. Reorder paths to make the counts nondecreasing.

### Lemma 4 (Finite calculation)

Condition (i) is impossible. Under (ii) only the following rows need be considered. The first column after the case gives counts, the second gives the complete set of outside indices in $H$.

$$
\begin{array}{ccl}
\hline
 & (m_i) & H\\
\hline
\mathrm{A}&(5)& 2,4,5\\
\mathrm{B}&(0,6)& 2,4,5,6\\
\mathrm{C}&(1,6)& 3,4,5,6,7\\
\hline
\end{array}
$$

In B and C the larger and smaller retained heads $h,l$ and the heavy sum satisfy

$$
.815<h<.85,\qquad .154<l<.19,\qquad U(H)<y+.015 .\tag{12}
$$

**Proof.** We give the full enumeration. The corresponding functions in `verify.py` are `lengths`, `possibilities`, `words` and `boxes`. All endpoints and tests are rational.

### Boxes

Starting with an empty vector and budget 1, append any integer $j$ at least the previous entry (initially zero) with $tQ^j$ strictly below the remaining budget. Subtract its cost and recurse. Test every vector reached with sum at least 4, including those that can be extended. Each entry costs at least $t$, so this terminates. For a fixed vector start with

$$
tQ^{m_i}\le h_i\le1 .
$$

On any closed box $\lambda_i\le h_i\le b_i$ discard if $\sum_i\lambda_i>1$. Otherwise tighten each $b_i$ to at most $1-\sum_{j\ne i}\lambda_j$. Sort the two endpoint vectors separately in decreasing order, obtaining $a_i,B_i$ as bounds on the sorted retained heads. Similarly sort the two lists

$$
(\lambda_i Q^{-j}:1\le j\le m_i)_i,\qquad
  (b_i Q^{-j}:1\le j\le m_i)_i
$$

to get lower and upper bounds $L_r,U_r$ on $u_r$ through $f$. Here $U_r$ denotes a box bound, while $U(F)$ denotes an actual lowered sum. The sorted bounds are valid because increasing entries cannot decrease any order statistic. A path keeps its count when generating its terms, even if head order changes inside a box.

For $H$ try one leader in $\{1,2,3\}$, any subset of $4,\ldots,f-1$, and $f$. Require

$$
\sum_{r\in H}U_r>y,\qquad
  \sum_{r\in H\setminus\{f\}} L_r\le1.
$$

The first test can rule out every choice at once if $U_1+\sum_{r=4}^f U_r\le y$.

### Condition (i)

For the other prefix $F$ try another leader and any subset of the remaining nonleaders before $f$. By (9), the heavy load before $f$ is at least $U(H)-w>y+E(I\cup J)-w$. The prefix covers that load and loses at most $E(I\cup J)$ on lowering. Thus require

$$
\sum_{r\in F} U_r+U_f>y,\qquad
  \sum_{r\in F} L_r\le1+\eta .
$$

### Condition (ii)

Before the final heavy item, the two-bin cut merges an initial segment of the retained heads with all of $H\setminus\{f\}$. Indeed every own item preceding $f$ is worth at least $x>t$. Try both possible next bins recursively, maintaining a load interval for each and an upper bound $v$ on the last value placed. Start the intervals at $[0,0]$ and $v=1$. This initial bound is valid since the own total and the pre-final heavy load are each at most 1.

If the next unread head is number $i$ in decreasing order and the next heavy index is $j$, either next value is at least $D=\max(a_i,L_j)$. Use zero for an exhausted head list and $j=f$ once all pre-final heavy items are used. A head that will come after $f$ is still a lower bound for the next item. Try the following moves, using only items still available.

* Read a head with upper bound $v'=\min(v,B_i)$.
* Read a pre-final heavy item with upper bound $v'=\min(v,U_j+U_f-t)$, valid by (10).

Require $D\le v'$ and the receiving bin's lower load at most the other bin's upper load. Add $[D,v']$ to its interval, set $v=v'$ and advance its pointer. At every node with all pre-final heavy items used, also try stopping. Require the own upper load to cover the heavy lower load, since $f$ goes to $H$. Both upper loads must exceed $y-U_f$ by (10). All tests are necessary. Intervals can retain extra orders, which only increases the work.

### Exhaustion

Close a box if no outside prefix survived and every surviving own order has one of the three displayed shapes. For B and C also require the endpoint bounds in (12), using $\sum_{j\in H}U_j$ for the upper sum. Otherwise bisect the longest tightened side at its midpoint, taking the first in case of a tie. Visit both closed halves. Thus the children cover the parent after tightening. The program treats reaching an unresolved node at depth 20 as failure.

There are 138 count vectors and $f\le10$. The search visits 2,322 boxes, closes 1,230 leaves and reaches depth 15. Respectively 1, 2 and 6 leaves allow A, B and C. These counts can be reproduced by running `python3 verify.py`. This proves the lemma.
∎

## 8  Regrouping after two rejections

All three cases have condition (ii), so $P(I),P(J)\le1$ and neither bundle passed the score test. Label them so that $1\in I$ in outside order. Write $c_i=Q^{-i}$ and $h$ for the largest head. For $i$ through the count of its path we have $p_i\ge hc_i$, since that path alone supplies $i$ terms of at least this size. Also

$$
p_1\le hc_1+E(I\cup J),\qquad
 \min(P(I),P(J))>1-(U(H)-y).\tag{13}
$$

The latter follows by subtracting $U(H)$ and at most 1 from the lowered total. We will use the score of $J$ evaluated as an own bundle for the same observer. Outside $J$ the total is at most $3+x$, and at cap $h$ the head itself costs zero.

### A single retained head (A)

Here $Z=c_2+c_4+c_5$ gives $U(H)=hZ$. Hence

$$
h>y/Z>.975,\quad E(I\cup J)<Z-y<.028,
  \quad P(J)>.972 .
$$

As $x\le1/2$ by deletion in $H$, the score of $J$ at $h$ exceeds $.972-.32(3+.5-.975)>\beta$. For a possible witness for $J$, put the head alone, pair positions 1 and 2, and put the rest together. The pair passes since $p_1\le c_1+.028<.972$. Rejection forces the total of the remaining part to exceed $P(J)$, so

$$
1-h+P(I)-p_1+p_4+p_5>P(J).
$$

Use (13), $P(I)\le1$ and $p_4\le1-p_2$ to obtain

$$
p_5>t-1+h(1+c_1-c_4-c_5)>.274.
$$

This lower bound protects $S$ itself. At cap $p_5$ its head reaches the cap. All strictly smaller outside items are in $I,J$ and exclude their leaders 1 and 3. Therefore

$$
C_Q(S,p_5)>.274-.32\big(2-.975(c_1+c_3)\big)>\beta.
$$

### Two retained heads (B and C)

The head with six counted successors is $h$ since $tQ^6>.19$. Write $i=2$ in B and $i=3$ in C for the heavy leader. We have $E(I\cup J)<.015$, $P(J)>.985$ and $x\le1/3$. The score of $J$ at $h$ exceeds $.815-.32(3+1/3-.815)>\beta$. This time the following witness always works for $J$.

| First part | Second part | Third part |
|---|---|---|
| Head $h$ and position $i$ | Positions 1, 4 and head $l$ | All remaining goods outside $J$ |

The pair passes since $p_i\le p_1\le c_1+.015$ and $h<.85$. In the triple $l$ is smallest since $p_4\ge hc_4>.19$. By the heavy deletion bound,

$$
p_1+p_4\le 1+.015-h\left(c_i+\sum_{j=5}^{f-1}c_j-c_1\right)<.985
$$

for both $(i,f)=(2,6),(3,7)$. The last part has total at most

$$
1-h-l+1-hc_1+\sum_{j=5}^{f}p_j .
$$

In B, $p_5+p_6\le1-hc_2$ since $p_6\le p_4$. In C, $p_5+p_6+p_7\le3(1-h(c_3+c_4))/2$ since $p_7\le(p_5+p_6)/2$. Substituting $h>.815$, $l>.154$ bounds the total by less than $.985$ in both cases. So $J$ should have been accepted, a contradiction.

We have proved that either the lowered total suffices in (6) or a cap protects $S$. In each case $qs\ge\beta$ in units of its own predicted value. This completes Theorem 3.

## 9  A limit of regrouping at four thirds

Does failure of both earlier bundles, even after trying all possible witnesses, suffice to protect the last cut at $4/3$? The answer for this inference is no. The following example allows a completely fair ordered assignment. It does not force an online rule to choose that assignment.

### Proposition 1

For four people at $q=4/3$, there are ordered rows and bundles $I,J,S,H$ separating the first four ranks with the following properties in the row of a remaining observer.

* Neither $I$ nor $J$ has an EEFX witness, even with unrestricted regrouping of its complement.
* $S,H$ are a two-bin LPT cut of the rest. They have equal value above both rejected values and both have witnesses.
* For either choice of the observer's bin, the picking simulation of Section 2 can give her an EEFX factor that tends to zero, slowly, as the list grows.

**Proof.** Use $m=8L$ ranks, $L\ge2$. Join the points $(8k,1/(64+8k))$, $0\le k\le L$, by straight lines. Use the interpolated values $p_r$ at ranks $1\le r\le m$. They are strictly decreasing, in arithmetic progression within each block of eight. In particular

$$
\frac1{64+r}\le p_r\le\frac1{64+r-8},
$$

by convexity and monotonicity. Use the following positions within each block.

$$
\begin{array}{lcccc}
\hline
 &I&J&S&H\\
\hline
\text{Every block except the second}&1,8&2,7&3,6&4,5\\
\text{Second block}&\varnothing&\varnothing&1,4,5,8&2,3,6,7\\
\hline
\end{array}
$$

Each ordinary block gives all four the same value. In each successive group of four retained items of $S\cup H$, the first and fourth balance the middle two, just as LPT requires. Thus $S,H$ finish tied and have witnesses. The whole second block has value at least $8/80$. If $V=P(I)=P(J)$, the total exceeds $4V$ by at least $8/80>3/64$. But an EEFX witness for either cheap bundle would give total at most $4V+3/64$, by adding back one deleted item per outside part. This proves the first two claims.

For completeness the other two people can receive $I,J$ with exact ordered EEFX in their own rows. Give both the same strictly decreasing row with first eight entries

$$
120,119,106,105,104,103,102,101
$$

and subsequent entries $2^{-r}$ at rank $r$. Both bundles are proportional since each has at least 221 and the total is below 861. Give both remaining people the interpolated row. All rows have their first entry below one quarter of their totals.

Fix either $A=S$ or $A=H$. For every $r$ at most $r/4+4$ of the first $r$ ranks belong to $A$. Completed blocks contribute at most two excess items and a partial block contributes at most two more, by the table. Thus the $j$th outside rank $g_j$ satisfies $g_j\le4(j+4)/3$. Writing $b=m-|A|=6L-2$, we obtain

$$
p_j\ge p_{g_j}\ge\frac1{64+g_j}
  \ge \frac{3}{4(64+j-8)}\ge\frac34p_j
  \qquad(1\le j\le b).
$$

Send the outside ranks in order, truthfully in every row. Each arrival goes to its prescribed turn. Indeed strict ranks make earlier remaining turns choose their larger hypothetical goods and the turn of the arrival take it. Now only turns of $A$ remain. Give the observer the sequence $3p_j/4$ for $b<j\le m$ and complete the other rows exactly. The observer's row is already sorted and meets (1). Her true total is bounded by

$$
\frac{3(2L+2)}{4(64+b-8)}<1 .
$$

The outside total diverges by the harmonic lower bound. In every witness some part has at least a third of that total, and deletion costs at most $1/64$. This proves the last claim.
∎

The example concerns the information available from two rejections and a particular cut. A different division of the remaining ranks, or a different choice at an earlier step, could change the result.

### An exact threshold for one rule in every group size

The same shift separates a natural rule from the unrestricted question. Suppose all forecast rows are identical. Make one $n$-bin LPT cut, give one bin to each person and use Section 2 to implement the turns. The true rows may still have different values and arrival orders.

### Proposition 2

For $n\ge3$ this rule is consistent and has a positive guarantee exactly for $q<n/(n-1)$. Below that threshold the guarantee is at least
$[1-(n-1)(q-1)]/(4nq)$.

**Proof.** The witness is the cut itself. Put $\Delta=1-(n-1)(q-1)>0$ for the positive direction. With $N$ bins left, an item worth at least the current average, if first, can never acquire a positive companion. Otherwise, immediately before that placement all loads would already reach the average while some positive value remained. Delete that bin and repeat. The cut induced on the other bins is still LPT, as no positive item went to the deleted bin after its first. Zero companions do not affect scores. The deleted bin scores at least $\Delta$ times its value, and earlier deletions cost nothing at a maximizing cap for the surviving row. If a single bin remains the same cap argument applies. When every item is below average, use exactly the $d=0$ estimate of Lemma 2 with $Q=q$. This argument requires only $q-1<1/(n-1)$, and gives $\Delta/(4n)$ times the bin value before division by $q$.

For failure take $m=2nL$, $c=4n^2$, and interpolate $1/(c+r)$ at multiples of $2n$ as above. Within each block of $2n$ items, the minimum exceeds half the maximum. Starting at equal loads, each bin gets one of the first $n$ items and then one of the remaining $n$ in reverse order of first assignment. Indeed a bin with two new items already exceeds any bin with one. The arithmetic progression restores equal loads after the block. Thus any bin $A$ has at most $r/n+2$ of the first $r$ ranks. Its $j$th outside rank satisfies $g_j\le n(j+2)/(n-1)$, so

$$
p_{g_j}\ge\frac1{c+g_j}\ge\frac{n-1}{n(c+j-2n)}\ge\frac{n-1}n p_j .
$$

Send all outside ranks first as before, followed in the target row by $(n-1)p_j/n$ for $2(n-1)L<j\le m$. The received total is at most $2L/(c+2(n-1)L-2n)$, while the outside total diverges and each deletion saves at most $1/c$. This proves failure at the endpoint and above.
∎

In fact the negative argument needs only one bin with at most $r/n+B$ turns through each rank $r$, for fixed $B\ge0$. Increase the shift to $c\ge 2n^2+nB$ and replace 2 by $B$ in the position bound. The outside length is at least $(1-1/n)m-B$, so the final segment still has bounded total. Any picking rule imposing that count bound on every ordered profile therefore has the same upper limit.

### How to evaluate a different cut

We can compute the worst possible received value for any prescribed set of turns in a single scan. The calculation also identifies the worst outside goods.

### Lemma 5

Fix turns $A$ for an observer in Section 2. List the outside ranks $g_1<\cdots<g_b$. Starting at $i_0=0$, set

$$
i_j=\min\{i>i_{j-1}: P_i\le qP_{g_j}\},
  \qquad D=\{1,\ldots,m\}\setminus\{i_1,\ldots,i_b\}.
$$

The observer receives at least $P(D)/q$. If every forecast row is strictly decreasing, equality is attainable with outside values exactly $P_{g_j}$ and all other rows truthful.

**Proof.** Inductively $i_j\le g_j$, since $g_j$ is eligible. Let $h_1<\cdots<h_b$ be the outside positions in the sorted true row. By domination $P_{h_j}\le qT_{h_j}\le qP_{g_j}$, so $h_j\ge i_j$ by induction. The sum of predictions at the complementary positions is therefore at least $P(D)$. This proves the bound.

For attainment send outside ranks first, truthfully, as in Proposition 1. Only turns of $A$ remain. Send $P_i/q$ for $i\in D$ in the observer's row. Pair each earlier value $P_{g_j}$ with $P_{i_j}$, valid since $P_{i_j}/q\le P_{g_j}\le P_{i_j}$. The remaining pairs also fit. Sorting preserves both inequalities. Thus the minimum own value and the coordinatewise maximum outside values occur together.
∎

For $x>0$ let $N(x)$ count predictions at least $x$ and $A(x),D(x)$ count such ranks in the indicated sets. The scan gives

$$
D(x)=\max_{y\ge x}\big(N(y)-N(y/q)+A(y/q)\big).\tag{14}
$$

Indeed at level $y$ at most $N(y/q)-A(y/q)$ outside ranks can cover the first $N(y)$ demands. Conversely whenever the scan skips a demand of value $y$, it has used every such outside rank. At the last skip of that value the deficit is exactly the cumulative number skipped, counting the unused tail as skips. Taking $y$ above all values includes zero.

### Proposition 3

Keep the two earlier assignments in Proposition 1. At $q=4/3$, among all consistent ways of splitting the remaining turns and using Section 2, the best worst-case EEFX factor tends to $1/2$ as $L\to\infty$.

**Proof.** Write $F=S\cup H$ for the free ranks, $M$ for the interpolated row total and $B$ for its second block's value. The first $r$ ranks contain $r/2+O(1)$ free ranks, uniformly in $r,L$. For any $A\subseteq F$ we claim

$$
P(D)/q\le P(A)/2+O(1)
$$

in that row, with equality up to $O(1)$ if $A$ consists of all free ranks in one interval $(a,b]$.

For $y\ge q/(64+m)$ the harmonic bounds give $N(y)=N(y/q)/q+O(1)$, since both counts differ from the corresponding reciprocal by a bounded amount. Put $r=N(y/q)$. The expression in (14) is

$$
A(y/q)-r/4+O(1)\le A(y/q)/2+O(1)
$$

because $A(y/q)\le r/2+O(1)$. Taking the maximum for $y\ge x$ gives $D(x)\le A(x/q)/2+O(1)$ above the cutoff. Integrate in $x$ from zero to $qP_1$. Each rank contributes its value to the integral of its count, with the extra factor $q$ for $A(x/q)$. The omitted interval below the cutoff costs at most $qm/(64+m)$. This proves the claim's upper bound.

For an interval use $y=x$ in (14). When $a<r\le b$ we have $A(x/q)=(r-a)/2+O(1)$, so $D(x)\ge A(x/q)/2-a/4-O(1)$. The extra error integrates to a constant since $x\le qP_{a+1}\le q/(57+a)$. For $r\le a$ there is no contribution from $A$. For $r>b$, use $A(x/q)\le b$ and $x\le q/(57+b)$. This proves the reverse estimate.

Now $P(F)=M/2+B/2$. In any split one person has $P(A)\le M/4+B/4$. By Lemma 5 she can receive at most $M/8+O(1)$ while some outside part in every witness retains at least $M/4-O(1)$ after deletion. Since $M\to\infty$, this proves the upper limit.

For attainment give one person free ranks in order until their value first reaches $P(F)/2$. Give the other person the rest. Both values exceed $M/4$ since $B/4\ge1/40>P_1$, so both have witnesses. Both are intervals within $F$, hence each receives at least half her predicted value less a bounded amount. The outside comparisons are at most her predicted value. The owners of $I,J$ each keep two of the top eight matched predictions by domination. Only those eight can cover the eight true values of at least $101/q$ in their respective rows. Thus each receives at least $202/q$, more than half her predicted bundle value of less than 222. All four have exact guarantees on correct rows. This proves the lower limit.
∎

## 10  Implementation and limits

### Finding the witnesses

One might think that an acceptance test needs a search through all partitions of the outside goods. In fact $n^{O(n)}\operatorname{poly}(m)$ arithmetic operations suffice. Fix the divider order and all tie rules. After preprocessing, generate a list of partitions before choosing any matchings. At a node cut by LPT and record the full partition, including all earlier assignments. For each $d$ from 1 to one less than the current number of people, choose any $d$ current bins and any $d$ people including the divider, remove them and recurse. Pairings within that removal have no effect on the next cut. Every actual history occurs, including both options at the first assignment. There are at most $2^n$ sequences of removal sizes. A step of size $d$ has at most $n^{2d}$ choices and the sizes on a path sum to at most $n$.

For a proposed bundle, permit a witness from any recorded partition containing it. In the score test also allow LPT on its complement and, with four survivors, any two disjoint outside subsets of size at most three each with the remainder as the third part. Test all these possibilities in the same fixed universe at every step. The two-part test uses only recorded partitions. The negative checks in condition (ii) consult the restricted score test.

Every use of acceptance in Lemma 2 has its witness on this list. Proportionality uses LPT of the complement. All comparisons at a cut use that entire recorded partition, including when an assigned bundle is reconsidered. The contradictions in Section 8 use parts of sizes one and two or two and three. Thus restricting the tests preserves the proof. Enumerating matchings also fits the bound. For rational inputs all comparisons, scores and sums use polynomial bit length at fixed $n$. The box calculation proves a constant once and is never run on arrivals.

### What remains open

The gap at four is $33/25<q<3/2$. The natural next target for these cuts is $4/3$. At that point $1-3(Q-1)$ vanishes. Also, (6) would require a total strictly below 3 for a fixed positive margin, so the argument giving $w>t>0$ would lose its cutoff. Proposition 1 shows why testing all possible regroupings of the two rejected bundles alone cannot fix the endpoint. We do not know whether the true threshold stays at $3/2$ for every group size.
