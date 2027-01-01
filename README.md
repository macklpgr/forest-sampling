# Exact sampling of unrooted forests

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/forest-sampling/releases/tag/v1.0.0)

A loop-erased walk with one extra choice at each vertex samples a uniform acyclic edge set in linear expected time. The extra choice deletes the tip of the current path. Pairing each such deletion on a nonsingleton path with the incoming edge gives a bijection between runs and pairs consisting of a forest and a heap of erasures. The two objects are independent. We determine the joint law of the visit counts and the expected time spent on each path.

## Scope and verification

The expected instruction count is n + 2m for the full sampler on a loopless graph with unit weights. The linear bound uses random words. For large integer weights the direct sampler can be slow. The paper also gives a contraction algorithm. Independence holds for the heap under a fixed vertex order. Chronological order carries extra information.

Use Python 3.10 or later. Edge labels are list positions. To sample a triangle, run `from forest import sample` and then `sample(3, [(0,1), (1,2), (2,0)])`. The returned edges are the selected labels. Weighted edges take a nonnegative integer as a third entry.

Run `python3 -B check/checks.py` and compare with [the recorded output](check/output.txt). Exact checks include 78 graphs and 10,028 completed histories of bounded length.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/forest-sampling/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
