"""Finite exact checks, including the unbounded duration of a round."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from forest import sample, sample_by_contraction

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions")


def forests(n, edges):
    """Enumerate by subsets, retaining labels, component IDs and weights."""
    for mask in range(1 << len(edges)):
        ids = tuple(k for k in range(len(edges)) if mask >> k & 1)
        cc, mass = list(range(n)), 1
        for k in ids:
            u, v, w = edges[k]
            a, b = cc[u], cc[v]
            if a == b:
                break
            cc = [a if t == b else t for t in cc]
            mass *= w
        else:
            yield frozenset(ids), cc, mass


def pin_factor(cc, pins, avoid=None):
    return prod(1 + sum(p for i, p in enumerate(pins) if cc[i] == c)
                for c in set(cc) if c != avoid)


def incidence(n, edges):
    adj = [[] for _ in range(n)]
    for k, (a, b, w) in enumerate(edges):
        adj[a].append((b, k, w))
        adj[b].append((a, k, w))
    return adj


def occupation(adj, start, done, pins):
    """Solve the transposed generator equations with one unit of source."""
    states = [((start,), ())]
    for path, labels in states:
        for j, k, _ in adj[path[-1]]:
            if j not in done and j not in path:
                states.append((path + (j,), labels + (k,)))
    idx = {s: i for i, s in enumerate(states)}
    size = len(states)
    a = [[Q(0)] * (size + 1) for _ in states]
    a[0][-1] = Q(1)
    for col, (path, labels) in enumerate(states):
        i = path[-1]
        a[col][col] += 1 + pins[i] + sum(w for _, _, w in adj[i])
        if labels:
            a[idx[path[:-1], labels[:-1]]][col] -= 1
        for j, k, w in adj[i]:
            if j in done:
                continue
            if j in path:
                r = path.index(j)
                nxt = path[:r+1], labels[:r]
            else:
                nxt = path + (j,), labels + (k,)
            a[idx[nxt]][col] -= w
    for j in range(size):
        assert a[j][j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(size):
            t = a[i][j]
            if i != j and t:
                a[i] = [x - t*y for x, y in zip(a[i], a[j])]
    return {s: row[-1] for s, row in zip(states, a)}


def check_graph(n, edges):
    adj = incidence(n, edges)
    fs = list(forests(n, edges))
    vertices = frozenset(range(n))
    zero = (0,) * n
    checked = hits = laws = 0
    for pins in (zero, tuple(Q(i + 1, i + 2) for i in range(n))):
        z = sum(w * pin_factor(cc, pins) for _, cc, w in fs)
        for u in vertices:
            for (path, labels), time in occupation(adj, u, set(), pins).items():
                direct = sum(w * pin_factor(cc, pins, cc[u]) for f, cc, w in fs
                             if f.issuperset(labels))
                assert z * time == direct
                checked += 1

        # A choice of an extra pin kills the entire run. Accumulate only
        # surviving outputs. This integrates histories of every length.
        @lru_cache(None)
        def finish(done):
            if done == vertices:
                return {frozenset(): Q(1)}
            u = min(vertices - done)
            out = defaultdict(Q)
            for (path, labels), time in occupation(adj, u, done, pins).items():
                ends = [(labels + (k,), w) for j, k, w in adj[path[-1]] if j in done]
                if not labels:
                    ends.append(((), 1))
                if not ends:
                    continue
                rest = finish(done.union(path))
                for chosen, w in ends:
                    for f, prob in rest.items():
                        out[f.union(chosen)] += time * w * prob
            return dict(out)

        assert finish(frozenset()) == {f: Q(w) / z for f, _, w in fs}
        laws += 1
        if pins == zero:
            for v in vertices:
                assert finish(frozenset([v])) == {f: Q(w) / z for f, _, w in fs}
                laws += 1
                for u in vertices - {v}:
                    times = occupation(adj, u, {v}, zero)
                    assert z * times[((u,), ())] == sum(
                        w for _, cc, w in fs if cc[u] != cc[v])
                    for (path, labels), t in times.items():
                        for j, k, rate in adj[path[-1]]:
                            if j == v:
                                assert t * rate * z == sum(
                                    w for f, _, w in fs if f.issuperset(labels + (k,)))
                                hits += 1
        finish.cache_clear()
    return checked, hits, laws


def pieces(adj):
    # Represent a cycle by its outgoing label at each vertex.
    for r in range(2, len(adj) + 1):
        for path in permutations(range(len(adj)), r):
            if min(path) != path[0]:
                continue
            choices = [[k for j, k, _ in adj[u] if j == v]
                       for u, v in zip(path, path[1:] + path[:1])]
            for labels in product(*choices):
                arrows = tuple(sorted(zip(path, labels)))
                yield 'cycle', arrows
                if r == 2 and labels[0] == labels[1]:
                    yield 'dimer', arrows


def heap_key(n, records):
    return tuple(tuple(p for p in records if i in dict(p[1])) for i in range(n))


def check_histories(n, edges, budget, skip):
    """Compare two finite sets, bounded by the number of erased instructions."""
    adj = incidence(n, edges)
    parts = [p for p in pieces(adj) if not skip or 0 not in dict(p[1])]

    def heaps(left, prefix=()):
        yield heap_key(n, prefix)
        for p in parts:
            if len(p[1]) <= left:
                yield from heaps(left - len(p[1]), prefix + (p,))

    keys = set(heaps(budget))
    pending = {(f, h) for f, _, _ in forests(n, edges) for h in keys}
    total = len(pending)
    # Branch over all possible tickets of the actual implementation. Replay
    # independently with immutable prefixes to identify the erased heap.
    class More(Exception):
        pass

    def visit(tape):
        stream = iter(tape)

        def draw(d):
            t = next(stream, None)
            if t is None:
                raise More(d)
            assert 0 <= t < d
            return t

        try:
            got = sample(n, edges, skip_first=skip, randbelow=draw)
        except More as ex:
            if len(tape) < n - skip + budget:
                for t in range(ex.args[0]):
                    visit(tape + (t,))
            return
        done = {0} if skip else set()
        path, labels, output, records = (), (), [], []
        counts = [0] * n
        for ticket in tape:
            if not path:
                path = (min(set(range(n)) - done),)
            i = path[-1]
            counts[i] += 1
            if ticket == 0:
                if labels:
                    records.append(('dimer', tuple(sorted((v, labels[-1]) for v in path[-2:]))))
                    path, labels = path[:-1], labels[:-1]
                else:
                    done.add(i)
                    path = ()
                continue
            j, k, _ = adj[i][ticket - 1]
            if j in done:
                output.extend(labels + (k,))
                done.update(path)
                path, labels = (), ()
            elif j in path:
                r = path.index(j)
                records.append(('cycle', tuple(sorted(zip(path[r:], labels[r:] + (k,))))))
                path, labels = path[:r+1], labels[:r]
            else:
                path, labels = path + (j,), labels + (k,)
        h = heap_key(n, records)
        assert len(done) == n and got == (output, counts)
        assert counts == [len(row) + 1 - (skip and i == 0) for i, row in enumerate(h)]
        pending.remove((frozenset(output), h))  # also rejects duplicates
    visit(())
    assert not pending
    return total


def check_contraction(n, edges):
    """Integrate each quotient round, then replay one tape per outcome."""
    actual = defaultdict(Q)

    def branch(reps, prob, tape, saved):
        ids = [k for k, (a, b, _) in enumerate(edges) if reps[a] != reps[b]]
        if not ids:
            stream = iter(tape)

            def draw(d):
                expected, ticket = next(stream)
                assert expected == d
                return ticket

            output, count = sample_by_contraction(n, edges, randbelow=draw)
            assert count == len(tape) and output == saved
            actual[frozenset(output)] += prob
            return
        live = [(reps[a], reps[b], w) for a, b, w in (edges[k] for k in ids)]
        u, v, _ = max(live, key=lambda e: e[2])
        adj = incidence(n, live)
        d = [1 + sum(w for _, _, w in row) for row in adj]
        times = occupation(adj, u, {v}, (0,) * n)
        assert sum(t * d[s[-1]] for (s, _), t in times.items()) <= n + 2 * len(live)
        for (path, labels), t in times.items():
            ends = [(labels + (k,), w) for j, k, w in adj[path[-1]] if j == v]
            if not labels:
                ends.append(((), 1))
            for chosen, w in ends:
                # Replay direct paths without erasures. Their probabilities
                # above include every possible set of intervening erasures.
                more = [(d[i], sum(rate for _, j, rate in adj[i] if j <= k))
                        for i, k in zip(path, chosen)] or [(d[u], 0)]
                # Use u as representative, independently of the code's v.
                nxt = [u if a in path or a == v else a for a in reps]
                branch(nxt, prob * t * w, tape + more, saved + [ids[k] for k in chosen])

    branch(list(range(n)), Q(1), [], [])
    fs = list(forests(n, edges))
    z = sum(w for _, _, w in fs)
    assert actual == {f: Q(w) / z for f, _, w in fs}
    return len(actual)


def examples():
    # A very heavy edge must be sampled without expanding its multiplicity.
    e = [(1, 1), (1, 0, 0), (0, 1, 2**200), (0, 1, 1)]
    assert sample(0, []) == ([], [])
    assert sample(2, e, skip_first=True, record_counts=False,
                  randbelow=lambda d: d-1) == ([3], [])
    assert sample(2, e, skip_first=True, randbelow=lambda d: d-1) == ([3], [0, 1])
    assert sample(2, e, skip_first=True, randbelow=lambda d: d-2) == ([2], [0, 1])
    assert sample_by_contraction(2, e, randbelow=lambda d: d-2) == ([2], 1)
    # Test a failed identification and, separately, a two-edge path.
    tickets = iter([0, 2])
    tri = [(0, 1, 4), (1, 2, 3), (0, 2, 1)]
    # After failure the two surviving labels are parallel. Ticket 2 uses label 1.
    assert sample_by_contraction(3, tri, randbelow=lambda d: next(tickets)) == ([1], 2)
    tickets = iter([5, 1])
    assert sample_by_contraction(3, tri, randbelow=lambda d: next(tickets)) == ([2, 1], 2)


    # Page 3. The same two dimers are erased in opposite orders.
    g = [(1, 4), (4, 0), (2, 3), (4, 5)]
    for seq, wanted in [([0, 0, 1, 0, 0, 0, 3, 0, 0, 0], []),
                        ([0, 1, 3, 0, 2, 1, 0, 0, 0, 0], [0, 1])]:
        tape = iter(seq)
        assert sample(6, g, randbelow=lambda d: next(tape)) == (wanted, [1, 1, 2, 2, 2, 2])

    # Counterexample on page 5. Enumerate all runs of exactly three draws.
    edges = [(0, 1), (0, 2), (2, 1), (2, 3)]
    mass = defaultdict(Q)
    for seq in product(range(4), repeat=3):
        stream = iter(seq)
        den = []

        def draw(d):
            den.append(d)
            assert d <= 4
            t = next(stream)
            if t >= d:
                raise StopIteration
            return t

        try:
            output, count = sample_by_contraction(4, edges, randbelow=draw)
        except StopIteration:
            continue
        assert count == 3
        mass[tuple(sorted(output))] += Q(1, prod(den))
    assert mass[()] == Q(1, 18) and mass[1, 2] == Q(1, 24)
    assert len(mass) == 14


if __name__ == "__main__":
    examples()
    cases = []
    for n in range(1, 5):
        es = [(i, j, 1) for i, j in combinations(range(n), 2)]
        cases.extend((n, list(sub)) for r in range(len(es)+1) for sub in combinations(es, r))
    parallel = [(0, 1, 1), (0, 1, 1), (1, 2, 1), (2, 0, 1)]
    cases += [(3, parallel), (4, [(0, 1, 2), (1, 0, 3), (1, 2, 7), (2, 0, 5), (2, 3, 4)]),
              (3, [(0, 1, Q(1, 2)), (0, 2, Q(2, 3)), (2, 1, Q(3, 5))])]
    rows = [check_graph(n, es) for n, es in cases]
    print(len(cases), "graphs")
    for label, col in zip(("stack occupations", "first-hit paths", "output measures"), zip(*rows)):
        print(sum(col), label)
    print(sum(check_contraction(n, es) for n, es in cases[:-1]),
          "individual contraction output probabilities on", len(cases) - 1, "graphs")
    graphs = [(3, parallel, 5), (4, [(0, 1, 1), (2, 3, 1)], 6),
              (4, [(i, j, 1) for i, j in combinations(range(4), 2)], 4)]
    for skip in (False, True):
        print(sum(check_histories(n, es, b, skip) for n, es, b in graphs),
              "completed histories, skip_first =", skip)
