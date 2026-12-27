#!/usr/bin/env python3
"""Exact checks for the paper. Python 3.9+, standard library only."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from random import Random

if not __debug__:
    raise SystemExit("Run without -O, since this verifier uses assertions.")


def lengths(q, t, left=F(1), start=0, seq=()):
    """All multisets satisfying the strict head budget, without a count cutoff."""
    if sum(seq) >= 4:
        yield seq
    i = start
    while t * q**i < left:
        yield from lengths(q, t, left - t*q**i, i, seq + (i,))
        i += 1


def successors(q, heads, sizes):
    return sorted((h/q**j for h, m in zip(heads, sizes)
                   for j in range(1, m+1)), reverse=True)


Q, T, ETA = F('1.32'), F('.12499'), F('.000001')
BETA = ETA/4


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items, k)


def words(a, b, lo, hi, heavy):
    """Enclose all decreasing LPT merges up to, but excluding, the final H item.
    Entries of heavy are the indices of H before that item. The final outside
    coordinate is its lowered value, in [lo[-1], hi[-1]].
    """
    def visit(i, j, last, left, right, bottom, top):
        # The first i own items have load in [left,right], the first j
        # H items in [bottom,top]. May the last H item go next?
        if (j == len(heavy) and right >= bottom
                and min(right, top) + hi[-1] > 1 + T):
            return True

        # Each possible next item precedes both as-yet unread items.
        x = a[i] if i < len(a) else 0
        y = lo[heavy[j]] if j < len(heavy) else lo[-1]
        lower = max(x, y)
        if i < len(a) and left <= top:
            upper = min(b[i], last)
            if lower <= upper and visit(i+1, j, upper, left+lower, right+upper,
                                         bottom, top):
                return True
        if j < len(heavy) and bottom <= right:
            upper = min(hi[heavy[j]] + hi[-1] - T, last)
            if lower <= upper and visit(i, j+1, upper, left, right,
                                         bottom+lower, top+upper):
                return True
        return False

    return visit(0, 0, 1, 0, 0, 0, 0)


def possibilities(m, low, high):
    lo, hi = successors(Q, low, m), successors(Q, high, m)
    a, b = sorted(low, reverse=True), sorted(high, reverse=True)
    f = sum(m)-1  # zero based, the final H item
    if hi[0] + sum(hi[3:]) <= 1 + T:
        return
    for leader in range(3):
        for tail in subsets(range(3, f)):
            heavy = (leader,) + tail
            gap = sum(hi[i] for i in heavy) + hi[f] - 1 - T
            if gap <= 0 or sum(lo[i] for i in heavy) > 1:
                continue
            # A distinct leader and any subset of the other preceding ranks.
            rest = [i for i in range(3, f) if i not in heavy]
            for j in range(3):
                if j == leader:
                    continue
                for s in subsets(rest):
                    p = (j,) + s
                    if (sum(hi[i] for i in p) + hi[f] > 1 + T
                            and sum(lo[i] for i in p) <= 1 + ETA):
                        yield 'outside'
            if not words(a, b, lo, hi, heavy):
                continue
            # Translate to the paper's one-based outside positions.
            case = (m, tuple(i+1 for i in heavy + (f,)))
            if case == ((5,), (2, 4, 5)):
                yield 'A'
            elif (case in (((0, 6), (2, 4, 5, 6)), ((1, 6), (3, 4, 5, 6, 7)))
                  and a[0] > F('.815') and b[0] < F('.85')
                  and a[1] > F('.154') and b[1] < F('.19') and gap < F('.015')):
                yield 'B' if m == (0, 6) else 'C'
            else:
                yield 'unresolved'


def boxes():
    stats = Counter()

    def visit(m, low, high, depth):
        room = 1 - sum(low)
        if room < 0:
            return
        high = tuple(min(u, l+room) for l, u in zip(low, high))
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'], depth)
        cases = set(possibilities(m, low, high))
        if cases <= {'A', 'B', 'C'}:
            stats['leaves'] += 1
            stats.update(cases)
            return
        assert depth < 20, (m, low, high, cases)
        i = max(range(len(m)), key=lambda j: high[j]-low[j])
        mid = ((low[i]+high[i])/2,)
        # Both halves are closed, including the shared midpoint.
        visit(m, low, high[:i]+mid+high[i+1:], depth+1)
        visit(m, low[:i]+mid+low[i+1:], high, depth+1)

    for m in lengths(Q, T):
        stats['roots'] += 1
        stats['max_f'] = max(stats['max_f'], sum(m))
        visit(m, tuple(T*Q**j for j in m), (F(1),)*len(m), 0)
    print('Four-person boxes', dict(stats))
    return stats


def regroup():
    c = [Q**(-i) for i in range(8)]
    e = Q-1
    assert 1-e*(3+T+2*ETA) > BETA
    assert (1-3*e)/16 > BETA

    # A. J's score, two easy parts, then the lower bound on p_5.
    z = c[2]+c[4]+c[5]
    h = F('.975')
    assert (1+T)/z > h and z-1-T < F('.028')
    assert F('.972')-e*(3+F('.5')-h) > BETA
    assert c[1]+F('.028') < F('.972')
    assert 1+c[1]-c[4]-c[5] > 0
    assert T-1+h*(1+c[1]-c[4]-c[5]) > F('.274')
    assert F('.274')-e*(2-h*(c[1]+c[3])) > BETA

    # B and C. A pair, a triple and the remaining goods.
    h, l = F('.815'), F('.154')
    assert h-e*(3+F(1, 3)-h) > BETA
    assert max(F('.85'), c[1]+F('.015')) < F('.985')
    assert h*c[4] > F('.19') and h*c[1] > F('.19')
    for i, f, r in [(2, 6, 1), (3, 7, F(3, 2))]:
        saving = c[i]+sum(c[5:f])-c[1]
        assert saving > 0 and 1+F('.015')-h*saving < F('.985')
        tail = 1-c[2]*h if i == 2 else r*(1-h*(c[3]+c[4]))
        assert 1-h-l + 1-h*c[1] + tail < F('.985')
    print('Three regroupings and all four-person margins passed.')


def general():
    def margin(k, q, eta):
        def interp(j):
            a = F(k*j, 2*k-2)
            i = int(a)
            return (1-(a-i)*(1-1/q))/q**i
        c = max(interp(j)-q**(-j) for j in range(2*k-1))
        return min((1-k*(q-1))/(4*(k+1)), eta/4, 1-(q-1)*(k+2*eta)-c)
    for k in range(3, 100):
        assert margin(k, 1+F(3, 4*k), F(1, 64*k)) >= F(1, 128*k*k)
    for k, q in [(4, F('1.2127')), (5, F('1.1656'))]:
        assert margin(k, q, ETA) > 0
    print('General bound for n = 4..100 and both numerical refinements passed.')


def value(p, s):
    return sum(p[i] for i in s)


def trim(p, s):
    return value(p, s) - min((p[i] for i in s), default=0)


def cut(p, goods, n):
    bins = [[] for _ in range(n)]
    loads = [0]*n
    for g in sorted(goods):
        j = min(range(n), key=lambda i: (loads[i], bool(bins[i])))
        bins[j].append(g)
        loads[j] += p[g]
    return tuple(map(frozenset, bins))


def cap(p, goods, own, q, x):
    return sum(min(p[g], x) - (0 if g in own else min(q*p[g], x)) for g in goods)


def certificate(p, own, n):
    """Independent packing search. Each next item is a smallest so far."""
    loads = [0]*(n-1)
    parts = [[] for _ in loads]
    target = value(p, own)
    outside = sorted(set(range(len(p)))-set(own))

    def pack(j):
        if j == len(outside):
            return True
        g = outside[j]
        tried = set()
        for i, w in enumerate(loads):
            if w > target or w in tried:
                continue
            tried.add(w)
            parts[i].append(g)
            loads[i] += p[g]
            if pack(j+1):
                return True
            loads[i] -= p[g]
            parts[i].pop()
        return False

    return parts if pack(0) else None


def endpoint():
    counts = []
    for h in range(3, 9):
        p = [2**j*3**(h+1-j) for j in range(h+1)]
        valid = {frozenset(s) for s in subsets(range(h+1))
                 if certificate(p, s, 3) is not None}
        total = 0
        for turns in product(range(3), repeat=h+1):
            bundles = [frozenset(j for j, x in enumerate(turns) if x == i)
                       for i in range(3)]
            if all(s in valid for s in bundles):
                total += 1
                assert bundles[turns[0]] == {0}
        counts.append(total)
        if h == 4:
            assert p == [243, 162, 108, 72, 48]
            assert all(frozenset(s) in valid for s in [(0,), (1, 4), (2, 3)])
            assert [2*x//3 for x in p] == p[1:]+[32]
    assert counts == [6, 6, 18, 24, 36, 36]
    print('All exact EEFX allocations for h = 3..8', counts)


def three(rows, hits):
    goods = frozenset(range(len(rows[0])))
    for i, row in enumerate(rows):
        if 3*row[0] >= sum(row):
            j, k = sorted({0, 1, 2}-{i})
            a, b = sorted(cut(rows[j], goods-{0}, 2), key=lambda s: value(rows[k], s))
            hits['singleton'] += 1
            return {i: frozenset({0}), j: a, k: b}

    bins = cut(rows[0], goods, 3)
    ok = [[i for i, s in enumerate(bins) if 3*value(row, s) >= sum(row)]
          for row in rows[1:]]
    for i, j in product(*ok):
        if i != j:
            hits['distinct'] += 1
            return {0: bins[3-i-j], 1: bins[i], 2: bins[j]}
    assert ok[0] == ok[1] and len(ok[0]) == 1
    heavy = bins[ok[0][0]]
    trials = []
    p = rows[1]
    avg = F(sum(p), 3)
    for d in bins:
        if d == heavy:
            continue
        a, b = sorted(cut(p, goods-d, 2), key=lambda s: value(p, s))
        if value(p, d) >= value(p, a):
            hits['take deletion'] += 1
            return {0: goods-heavy-d, 1: d, 2: heavy}
        trials.append((avg-value(p, a), d, a, b))
        if value(p, a) >= avg or 0 not in a:
            hits['simple trial'] += 1
            chosen = trials[-1]
            break
    else:
        r = min(trial[0] for trial in trials)
        if p[1]-F(2*p[0], 3) >= r:
            hits['second rank'] += 1
            chosen = min(trials, key=lambda trial: trial[0])
        else:
            hits['two caps'] += 1
            chosen = max(trials, key=lambda trial: cap(p, goods, trial[2], F(3, 2), r))
            assert cap(p, goods, chosen[2], F(3, 2), r) >= r/2
    _, d, a, b = chosen
    if value(rows[2], a) > value(rows[2], b):
        a, b = b, a
    return {0: d, 1: a, 2: b}


def match(graph):
    """Maximum matching followed by marking from the unmatched people."""
    owner = {}

    def add(i, seen):
        for j in graph[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or add(owner[j], seen):
                owner[j] = i
                return True
        return False

    for i in graph:
        add(i, set())
    marked = set(graph)-set(owner.values())
    while True:
        extra = {owner[j] for i in marked for j in graph[i]}
        if extra <= marked:
            break
        marked |= extra
    result = {i: j for j, i in owner.items() if i not in marked}
    assert result and not any(j in graph[i] for i in marked for j in result.values())
    return result, sorted(set(range(len(graph)))-set(owner))


def design(n):
    return Q if n == 4 else 1+F(3, 4*(n-1))


def many(rows, hits):
    """Section 5 with the finite catalogue of Section 10."""
    n = len(rows)
    q = design(n)
    eta = ETA if n == 4 else F(1, 64*(n-1))
    beta = min((1-(n-1)*(q-1))/(4*n), eta/4)
    group = tuple(range(n))
    goods = frozenset(range(len(rows[0])))
    allocation = {}
    while group:
        if not goods or len(group) == 1:
            allocation.update({i: goods for i in group})
            return allocation
        g = min(goods)
        i = next((i for i in group if len(group)*rows[i][g] >= value(rows[i], goods)), None)
        if i is None:
            break
        allocation[i] = frozenset({g})
        goods = goods-{g}
        group = tuple(j for j in group if i != j)
    size = len(group)
    leaders = frozenset(sorted(goods)[:size])
    records = {}

    def catalogue(people, free, past):
        bins = cut(rows[people[0]], free, len(people))
        partition = past + bins
        assert all(len(s & leaders) == 1 for s in partition)
        for s in partition:
            records.setdefault(s, set()).add(tuple(t for t in partition if t != s))
        for count in range(1, len(people)):
            for gone in combinations(bins, count):
                for team in combinations(people[1:], len(people)-count):
                    catalogue(team, free.difference(*gone), past+gone)
    catalogue(group, goods, ())

    @lru_cache(None)
    def score(i, s):
        p = rows[i]
        v = value(p, s)
        if not any(cap(p, goods, s, q, c*p[j]) >= beta*v
                   for j in goods for c in (1, q)):
            return False
        if any(all(trim(p, part) <= v for part in w)
               for w in [cut(p, goods-s, size-1), *records.get(s, ())]):
            return True
        if n == size == 4:
            for a in subsets_small(goods-s):
                if trim(p, a) > v:
                    continue
                for b in subsets_small(goods-s-a):
                    if trim(p, b) <= v and trim(p, goods-s-a-b) <= v:
                        return True
        return False

    @lru_cache(None)
    def accept(i, s):
        if score(i, s):
            return True
        p = rows[i]
        v = value(p, s)
        for w in records[s]:
            if any(trim(p, part) > v for part in w):
                continue
            cheap = [part for part in w if value(p, part) <= (1+eta)*v]
            if len(cheap) < 2:
                continue
            if n != 4 or len(cheap) == 3:
                return True
            h, = (part for part in w if part not in cheap)
            if any(value(p, [g for g in part if g < max(h)]) >= trim(p, h)
                   for part in cheap):
                return True
            if all(value(p, part) <= v and not score(i, part) for part in cheap):
                if all((value(p, [r for r in own if r < g]) <=
                        value(p, [r for r in other if r < g]))
                       for own, other in [(s, h), (h, s)] for g in own):
                    return True
        return False

    free = goods
    while group:
        hits['assigned '+str(size-len(group))] += 1
        divider = group[0]
        bins = cut(rows[divider], free, len(group))
        graph = {i: [j for j, s in enumerate(bins) if accept(i, s)] for i in group}
        assert len(graph[divider]) == len(group)
        matched, unmatched = match(graph)
        group = tuple(i for i in group if i not in matched)
        if size-len(group) == 1:
            options = [matched[divider], unmatched[0]]
            i = group[0]
            matched[divider] = next(j for j in options
                                    if all(accept(i, s) for s in
                                           cut(rows[i], free-bins[j], len(group))))
        for i, j in matched.items():
            assert accept(i, bins[j]) and all(not accept(k, bins[j]) for k in group)
            allocation[i] = bins[j]
            free = free-bins[j]
    return allocation


def subsets_small(s):
    for k in range(4):
        for t in combinations(s, k):
            yield frozenset(t)


def play(rows, assignment, true, bounds):
    n, m = len(rows), len(rows[0])
    pred = [list(row) for row in rows]
    turns = [i for g in range(m) for i in range(n) if g in assignment[i]]
    assert len(turns) == m
    own = [[] for _ in rows]
    outside = [[] for _ in rows]
    for g in range(m):
        current = []
        for i, p in enumerate(pred):
            # The last fitting index in decreasing order has smallest value.
            j = max(j for j, v in enumerate(p) if v >= true[i][g])
            current.append(p.pop(j))
        k = next(k for k, i in enumerate(turns)
                 if k == len(pred[i]) or current[i] >= pred[i][k])
        taker = turns.pop(k)
        for i in range(n):
            (own if i == taker else outside)[i].append((current[i], true[i][g]))
    for i, p in enumerate(rows):
        q = bounds[i]
        assert all(t <= a <= q*t for a, t in zip(p, sorted(true[i], reverse=True)))
        s = assignment[i]
        assert len(s) == len(own[i])
        assert all(a >= p[j] for j, (a, _) in zip(sorted(s), sorted(own[i], reverse=True)))
        out = sorted(set(range(m))-s)
        paired = dict(zip(out, sorted(outside[i], reverse=True)))
        assert all(t <= a <= p[j] for j, (a, t) in paired.items())
        cert = certificate(p, s, n)
        assert cert is not None
        v = value(p, s)
        earned = sum(t for _, t in own[i])
        assert q*earned >= value(p, forced_ranks(p, s, q))
        if q == 1:
            factor = 1
        elif n == 3:
            factor = (3-2*q)**2/(32*q)
        elif n == 4:
            factor = BETA/q
        else:
            factor = F(1, 128*(n-1)**2)/q
        assert earned >= factor*v
        for part in cert:
            vals = [paired[j][1] for j in part]
            assert earned >= factor*(sum(vals)-min(vals, default=0))


def streams():
    rng = Random(1227)
    hits = Counter()
    total = 0
    for n, count in [(3, 1500), (4, 350), (5, 60), (6, 4)]:
        q = F('1.49') if n == 3 else design(n)
        for k in range(count):
            m = rng.randint(n+1, 14 if n == 3 else 10) if k % 4 else rng.randint(1, 10)
            rows = [sorted((rng.randrange(1 if k % 2 else 0, 8 if k % 4 == 0 else 60)
                            for _ in range(m)), reverse=True) for _ in range(n)]
            if k == 0:
                rows[0] = [0]*m
            assignment = three(rows, hits) if n == 3 else many(rows, hits)
            assert sorted(g for s in assignment.values() for g in s) == list(range(m))
            for noisy in (False, True):
                bounds = [q if noisy and (i or k % 2) else F(1) for i in range(n)]
                true = []
                for row, bound in zip(rows, bounds):
                    stream = [F(v)/bound if rng.randrange(2) else v for v in row]
                    rng.shuffle(stream)
                    true.append(stream)
                play(rows, assignment, true, bounds)
                total += 1
    print('Online plays', total, dict(hits))


def targeted():
    # Both selection branches and matching after one to three assignments.
    cases = [
        ([17, 17, 15, 15, 12, 9, 3], [2444, 1296, 1296, 900, 841, 729, 64], 1, 2),
        ([20, 15, 13, 9, 5, 4, 3, 2], [2270, 1600, 1225, 1024, 324, 256, 225, 9], 1, 2),
        ([10, 9, 9, 8, 7, 7, 7, 7, 6, 6, 6, 5], [3]*6+[2, 2, 1, 0, 0, 0], 1, 3)]
    cases += [([n+2]*(n-1)+[1]*(n+3), [1]*(2*n)+[0]*2, n-2, 2) for n in (4, 5)]
    hits = Counter()
    for p, t, i, j in cases:
        rows = [p]*i+[t]*j
        n = len(rows)
        q = F('1.499') if n == 3 else design(n)
        alloc = three(rows, hits) if n == 3 else many(rows, hits)
        play(rows, alloc, rows, [F(1)]*n)
        play(rows, alloc, [[v/q for v in reversed(row)] for row in rows], [q]*n)
    assert all(hits[k] for k in ['second rank', 'two caps', 'assigned 1',
                                  'assigned 2', 'assigned 3'])
    print('10 targeted plays', dict(hits))


def old_witness():
    # Control: without testing the rejections, a superficially good
    # two-bin cut at Q really can lead to a vanishing value.
    p = [Q**(-i) for i in range(81)]
    goods = frozenset(range(len(p)))
    s, heavy = frozenset({0}), frozenset({2, 4, 5})
    assert cut(p, s|heavy, 2) == (s, heavy)
    i, j = cut(p, goods-s-heavy, 2)
    assert 1 in i and 3 in j and max(value(p, i), value(p, j)) <= 1
    assert trim(p, heavy) <= 1
    assert max(cap(p, goods, s, Q, x) for x in p) < BETA
    assert cap(p, goods, j, Q, 1) > BETA*value(p, j)
    assert max(p[1], value(p, goods-j-{0, 1, 2})) < value(p, j)
    assert p[-1]/Q < (BETA/Q)*p[4]
    print('81-rank control: weaker witness fails, rejection test protects it.')


def forced_ranks(p, own, q):
    """Ranks left by the ordered scan. Their sum divided by q is sharp
    for the Section 2 simulation on strictly decreasing forecast rows."""
    i, used = 0, []
    for g in range(len(p)):
        if g in own:
            continue
        while p[i] > q*p[g]:
            i += 1
        assert i <= g
        used.append(i)
        i += 1
    return set(range(len(p)))-set(used)


def scan_test():
    # Compare with every possible set of outside positions in sorted truth,
    # including ties and zeros. Also check the threshold count identity.
    tests = 0
    for p in ([12, 9, 7, 6, 4, 2, 1], [11, 10, 9, 8, 7, 6, 4, 2],
              [18, 18, 13, 7, 4, 4, 0, 0]):
        ranks = set(range(len(p)))
        for q in (F(1), F(4, 3), F(3, 2)):
            for a in subsets(range(len(p))):
                a = set(a)
                g = sorted(ranks-a)
                d = forced_ranks(p, a, q)
                best = min(value(p, ranks-set(h)) for h in combinations(range(len(p)), len(g))
                           if all(p[i] <= q*p[j] for i, j in zip(h, g)))
                assert value(p, d) == best
                # Demand ranks in d and truthful outside values together
                # satisfy both sorted inequalities, even when they interleave.
                true = sorted([p[j] for j in g]+[p[i]/q for i in d], reverse=True)
                assert all(t <= v <= q*t for t, v in zip(true, p))
                worst = 0
                for x in sorted(set(p), reverse=True):
                    worst = max(worst, sum(v >= x for v in p)-sum(q*p[j] >= x for j in g))
                    assert sum(p[i] >= x for i in d) == worst
                tests += 1
    print('Fixed turns: exhaustive outside positions and threshold counts for', tests, 'cases.')


def obstruction():
    """Section 9. Check both cuts, both shifted plays, and the strict rows."""
    for count in (2, 5, 12, 40, 200):
        p = []
        a, b, i, j = set(), set(), set(), set()
        for k in range(count):
            start = 8*k
            for r in range(1, 9):
                p.append(F(8-r, 8*(64+start))+F(r, 8*(72+start)))
            order = (a, b, b, a, a, b, b, a) if k == 1 else (i, j, a, b, b, a, j, i)
            for r, part in enumerate(order):
                part.add(start+r)
        assert cut(p, a|b, 2) == (a, b) and value(p, a) == value(p, b)
        assert all(p[r] > p[r+1] for r in range(len(p)-1))
        assert value(p, i) == value(p, j)
        assert sum(p) > 4*value(p, i)+3*max(p)
        assert sum(p) > 4*max(p)
        other = [120, 119, 106, 105, 104, 103, 102, 101]
        other.extend(F(1, 2**r) for r in range(9, len(p)+1))
        assert min(value(other, i), value(other, j))*4 > sum(other)
        assert sum(other) > 4*max(other)
        q = F(4, 3)
        for s in (i, j):
            assert value(other, s) < 222
            assert value(other, forced_ranks(other, s, q)) >= 202

        # Recut only the free ranks. Check every step of the count estimate
        # used for Proposition 3, on both sides of the new split.
        free = a | b
        target = value(p, free)/2
        total = 0
        for g in sorted(free):
            total += p[g]
            if total >= target:
                break
        for start, end in [(0, g+1), (g+1, len(p))]:
            s = free & set(range(start, end))
            assert 4*value(p, s) > sum(p)
            d = forced_ranks(p, s, q)
            assert 3*value(p, d) > value(p, s)  # finite samples only
            neg = [-v for v in p]
            left, right = sorted(s), sorted(d)
            for x in set(p) | {q*v for v in p}:
                if x < q/(64+len(p)):
                    continue
                r = bisect_right(neg, -x/q)
                u = bisect_right(neg, -x)
                ac, dc = bisect_right(left, r-1), bisect_right(right, u-1)
                assert abs(4*u-3*r) <= 4*65
                assert 2*dc <= ac+2*68
                if start < r <= end:
                    assert 4*dc >= 2*ac-start-4*70
        for s in (a, b):
            out = sorted(set(range(len(p)))-s)
            assert all(3*(g+1) <= 4*(r+5) for r, g in enumerate(out))
            stream = [p[g] for g in out]+[F(3, 4)*v for v in p[len(out):]]
            assert forced_ranks(p, s, q) == set(range(len(out), len(p)))
            assert all(3*x <= 4*y <= 4*x for x, y in zip(p, stream))
            assert stream == sorted(stream, reverse=True) and sum(stream[len(out):]) < 1
            if count <= 12:
                # Run the simulated prefix. With strict rows, all four rows
                # place its current value at exactly the same remaining rank.
                left = list(range(len(p)))
                for g in out:
                    k = next(r for r, x in enumerate(left) if p[x] <= p[g])
                    assert left[k] == g and other[left[k]] == other[g]
                    assert all(other[x] > other[g] for x in left[:k])
                    left.pop(k)
                assert set(left) == s
    print('Four-thirds obstruction and new interval cut at 2, 5, 12, 40 and 200 blocks.')


def lpt_limit():
    for n in range(3, 13):
        width = 2*n
        c = 4*n*n
        p = [F(width-j, width*(c+k*width))+F(j, width*(c+(k+1)*width))
             for k in range(12) for j in range(1, width+1)]
        bins = cut(p, range(len(p)), n)
        assert len(set(value(p, s) for s in bins)) == 1
        for s in bins:
            assert all(len(s & set(range(k, k+width))) == 2
                       for k in range(0, len(p), width))
            out = sorted(set(range(len(p)))-s)
            assert all(n*p[g] >= (n-1)*p[j] for j, g in enumerate(out))
            q = 1 + F(99, 100*(n-1))
            assert value(p, s)-(q-1)*value(p, out) == value(p, s)/100
    print('Identical-forecast LPT obstruction and margins for n = 3..12.')


def main():
    stats = boxes()
    assert (stats['roots'], stats['max_f'], stats['nodes'], stats['leaves'],
            stats['depth'], stats['A'], stats['B'], stats['C']) == (
                138, 10, 2322, 1230, 15, 1, 2, 6)
    assert T*Q**6 > F('.19')
    regroup()
    general()
    endpoint()
    streams()
    targeted()
    old_witness()
    scan_test()
    obstruction()
    lpt_limit()


if __name__ == '__main__':
    main()
