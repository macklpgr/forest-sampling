"""Exact unrooted spanning forests. Vertex IDs are 0,...,n-1.

Edge labels are list positions. Parallel labels are distinct. For a uniform
draw use pairs (u, v). Triples (u, v, w) supply nonnegative integer weights.
A custom randbelow(d) must give fresh uniform integers from range(d).
"""
from bisect import bisect_right
from secrets import randbelow as _draw
from typing import NamedTuple


class Sample(NamedTuple):
    edges: list[int]
    counts: list[int]


def _read(n, edges):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative vertex count")
    live = []
    for label, edge in enumerate(edges):
        u, v, w = (*edge, 1) if len(edge) == 2 else edge
        if any(type(x) is not int or not 0 <= x < n for x in (u, v)):
            raise ValueError("vertex outside range(n)")
        if type(w) is not int or w < 0:
            raise ValueError("expected a nonnegative integer weight")
        if u != v and w:
            live.append((u, v, w, label))
    return live


def _tables(n, live):
    adj = [[] for _ in range(n)]
    weighted = any(w != 1 for _, _, w, _ in live)
    ends = [[] for _ in range(n)] if weighted else None
    total = [1] * n                         # ticket 0 means pop
    for u, v, w, label in live:
        for i, j in ((u, v), (v, u)):
            adj[i].append((j, label))
            total[i] += w
            if weighted:
                ends[i].append(total[i])   # exclusive upper bounds
    return adj, ends, total


def _round(start, done, pos, tables, counts, randbelow):
    """Return new vertices and path labels. On failure return [start], []."""
    adj, ends, total = tables
    path, labels = [start], []
    pos[start] = 0
    while True:
        i = path[-1]
        if counts is not None:
            counts[i] += 1
        ticket = randbelow(total[i])
        if ticket == 0:
            if len(path) == 1:
                pos[i] = -1
                return path, labels
            keep = len(path) - 1
        else:
            k = ticket - 1 if ends is None else bisect_right(ends[i], ticket)
            j, label = adj[i][k]
            if done[j]:
                labels.append(label)
                for vertex in path:
                    pos[vertex] = -1
                return path, labels
            if pos[j] == -1:
                pos[j] = len(path)
                path.append(j)
                labels.append(label)
                continue
            keep = pos[j] + 1
        while len(path) > keep:
            pos[path.pop()] = -1
            labels.pop()


def sample(n, edges, *, skip_first=False, record_counts=True, randbelow=_draw):
    """Return output labels (as a set in list form) and choices per vertex.

    With skip_first=True, vertex 0 starts finished. Counts then exclude the
    first round. Set record_counts=False to omit the counters and return
    an empty counts list. For large weights use sample_by_contraction.
    """
    tables = _tables(n, _read(n, edges))
    done, pos = [False] * n, [-1] * n
    counts = [0] * n if record_counts else None
    if skip_first and n:
        done[0] = True
    output = []
    for start in range(n):
        if not done[start]:
            path, labels = _round(start, done, pos, tables, counts, randbelow)
            output.extend(labels)
            for vertex in path:
                done[vertex] = True
    return Sample(output, counts if record_counts else [])


def sample_by_contraction(n, edges, *, randbelow=_draw):
    """Return output labels and total choices, using a fresh maximum each round."""
    live = _read(n, edges)
    counts, output = [0] * n, []
    while live:
        start, target, _, _ = max(live, key=lambda edge: edge[2])
        done = [False] * n
        done[target] = True
        path, labels = _round(start, done, [-1] * n, _tables(n, live),
                              counts, randbelow)
        output.extend(labels)
        # Identify the whole successful path, or just the endpoints on failure.
        rep = list(range(n))
        for vertex in path:
            rep[vertex] = target
        live = [(rep[u], rep[v], w, label) for u, v, w, label in live
                if rep[u] != rep[v]]
    return output, sum(counts)
