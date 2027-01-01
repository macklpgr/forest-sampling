# Exact sampling of unrooted forests

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/forest-sampling/releases/tag/v1.0.1)

A loop-erased walk with one extra choice at each vertex samples a uniform acyclic edge set in linear expected time with independent uniform random words. The extra choice deletes the tip of the current path. Pairing each such deletion on a nonsingleton path with the incoming edge gives a bijection between runs and pairs consisting of a forest and a heap of erasures. The two objects are independent. We determine the joint law of the visit counts and the expected time spent on each path.

## Changes since [v1.0.0](https://github.com/macklpgr/forest-sampling/releases/tag/v1.0.0)

Clarified the inverse construction, instruction counts and computational model. Compared the algorithm with Dai’s earlier exact sampler and gave a random-bit bound for large integer weights.

## Scope and verification

The expected instruction count is n + 2m for the full sampler on a loopless graph with unit weights. The linear space bound omits the heap and visit counters. For large integer weights the direct sampler can be slow. The paper also gives a contraction algorithm. Independence holds for the heap under a fixed vertex order. Chronological order can carry extra information.

[Dai](https://doi.org/10.1239/aap/1222868191) gave exact samplers for the same weighted law by coupling from the past and rejection. Here each nonsingleton pop removes one edge locally.

Use Python 3.10 or later. Edge labels are list positions. To sample a triangle, run `from forest import sample` and then `sample(3, [(0,1), (1,2), (2,0)])`. The result has fields `edges` and `counts`. Set `record_counts=False` to omit the unbounded counters. Weighted edges take a nonnegative integer as a third entry.

Run `python3 -B check/checks.py` and compare with [the recorded output](check/output.txt). Exact checks include 78 graphs and 10,028 completed histories of bounded length.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean proves termination, the weighted and uniform output laws, independence from erasures and counts, geometric marginals and the expected draw count for finite loopless multigraphs with nonnegative weights. It constructs the graph catalogues from endpoints. Implementation, random-bit and storage costs remain outside Lean. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves the joint generating function for instruction counts, covariances at distinct vertices, the exact savings from skipping the first round and the unpinned first-round hit probabilities, occupation means and geometric mixtures. The continuous-time results, pinned occupation, tail bounds and computational costs remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/forest-sampling/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
