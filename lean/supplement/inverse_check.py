"""Exhaustive inverse replay into the tagged implementation on small graphs.

Uses one ticket per distinct labelled action, with interval width as its
multiplicity. The exact mass test is an integer cross multiplication.
No functions from the release's check suite are used.
"""
import importlib.util
from itertools import product
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")
sys.dont_write_bytecode = True
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 -B inverse_check.py /path/to/forest.py")
target = Path(sys.argv[1])
spec = importlib.util.spec_from_file_location("forest", target)
forest = importlib.util.module_from_spec(spec)
spec.loader.exec_module(forest)


def check(n, edges, bound, skip):
    adj = [dict() for _ in range(n)]
    den = [1] * n
    wt = {None: 1}
    for e, (x, y, weight) in enumerate(edges):
        assert weight > 0 and x != y
        wt[e] = weight
        for v, u in [(x, y), (y, x)]:
            adj[v][e] = u, den[v]
            den[v] += weight

    # Enumerate parent vectors, keeping exactly those with least roots.
    vertices = range(n)
    parents = []
    for vec in product(*[[None, *row] for row in adj]):
        valid = True
        for v in vertices:
            seen, u = set(), v
            while vec[u] is not None:
                if u in seen:
                    valid = False
                    break
                seen.add(u)
                u = adj[u][vec[u]][0]
            if not valid or u > v:
                valid = False
                break
        if valid:
            parents.append(vec)
    assert len({frozenset(x for x in vec if x is not None) for vec in parents}) == len(parents)

    # Each DFS closes at its least vertex, so rotation is quotiented out.
    parts = []

    def walk(start, v, arrows):
        for e, (u, _) in adj[v].items():
            if u < start:
                continue
            extended = {**arrows, v: e}
            if u == start:
                parts.append((extended, False))
                if len(extended) == 2 and extended[start] == e:
                    parts.append((extended, True))
            elif u not in extended:
                walk(start, u, extended)

    for v in range(int(skip), n):
        walk(v, v, {})
    empty = tuple(() for _ in vertices)
    # Hash the complete vertex queues. Equal keys must give equal factors.
    heaps = {empty: (1, 1)}
    todo = [empty]
    for h in todo:
        left = bound - sum(map(len, h))
        for k, (arr, flagged) in enumerate(parts):
            if len(arr) > left:
                continue
            key = tuple(row + (k,) if i in arr else row for i, row in enumerate(h))
            labels = set(arr.values()) if flagged else arr.values()
            val = (heaps[h][0] * prod(wt[e] for e in labels),
                   heaps[h][1] * prod(den[i] for i in arr))
            if key not in heaps:
                heaps[key] = val
                todo.append(key)
            else:
                assert heaps[key] == val

    # Generate the chronological tape directly from the queues. An incoming
    # edge can wait on the path through multiple other erasures.
    tapes, delayed, closures = set(), 0, 0
    for vec in parents:
        out = [e for e in vec if e is not None]
        base = prod(wt[e] for e in out), prod(den[int(skip):])
        for h, (q_num, q_den) in heaps.items():
            cursor = [0] * n
            done = {0} if skip else set()
            tape, calls = [], []
            num, denom = 1, 1
            for s in vertices:
                if s in done:
                    continue
                path, pending = [s], []
                while path:
                    v = path[-1]
                    k = h[v][cursor[v]] if cursor[v] < len(h[v]) else None
                    e = vec[v] if k is None else parts[k][0][v]
                    u, ticket = (None, 0) if e is None else adj[v][e]
                    pop = k is not None and parts[k][1] and u in path
                    if pop:
                        assert path[-2] == u
                        closures += 1
                        delayed += pending[-1][1] + 1 < len(tape)
                    calls.append(den[v])
                    tape.append(0 if pop else ticket)
                    num *= 1 if pop else wt[e]
                    denom *= den[v]
                    if u is None or u in done:
                        assert all(a is None for a, _ in pending) and k is None
                        assert u is not None or len(path) == 1
                        done.update(path)
                        break
                    if u not in path:
                        pending.append((k, len(tape) - 1))
                        path.append(u)
                    else:
                        i = path.index(u)
                        assert k is not None and set(path[i:]) == set(parts[k][0])
                        assert all(a == k for a, _ in pending[i:])
                        for z in path[i:]:
                            assert h[z][cursor[z]] == k
                            cursor[z] += 1
                        path, pending = path[:i+1], pending[:i]
            assert cursor == list(map(len, h))
            assert num * base[1] * q_den == denom * base[0] * q_num
            assert tuple(tape) not in tapes
            tapes.add(tuple(tape))

            it = iter(zip(calls, tape))

            def draw(d):
                expected, ticket = next(it)
                assert d == expected and 0 <= ticket < d
                return ticket

            result = forest.sample(n, edges, skip_first=skip, randbelow=draw)
            assert next(it, None) is None
            assert sorted(result.edges) == sorted(out)
            assert result.counts == [len(row) + 1 - int(skip and v == 0)
                                     for v, row in enumerate(h)]
    assert len(tapes) == len(heaps) * len(parents)
    print(f"n={n} m={len(edges)} erased<={bound} skip={int(skip)} "
          f"{len(parents)} forests x {len(heaps)} heaps = {len(tapes)} tapes, "
          f"{closures} dimers ({delayed} delayed)")
    return len(tapes), delayed


if __name__ == "__main__":
    runs = [
        (0, [], 0),
        (1, [], 0),
        (3, [(0, 1, 2), (0, 1, 5), (1, 2, 3), (2, 0, 7)], 6),
        (4, [(0, 1, 2), (1, 2, 3), (2, 3, 5), (3, 0, 7)], 6),
        (5, [(0, 1, 4), (1, 3, 3), (2, 4, 2)], 8),
    ]
    checked = [check(n, edges, bound, s)
               for n, edges, bound in runs for s in [False, True] if n or not s]
    assert sum(d for _, d in checked) > 0
    print(f"Total {sum(t for t, _ in checked)} inverse replays, "
          f"{sum(d for _, d in checked)} delayed dimer closures.")
