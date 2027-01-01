# Joint counts and the first round

These proofs extend *Exact sampling of unrooted forests*.
[RoundCounts.lean](RoundCounts.lean) imports all results transitively.

The input `G : Forest.Multigraph V E` has finite vertex and edge-label
types. Each label has two distinct endpoints and a finite nonnegative
weight. Parallel labels, zero weights and isolated vertices are allowed.
A `Forest.Network.Order V` lists every vertex once. Counts come from the
accepted instruction words of the released sampler.

Write $D_i$ for one plus the total incident weight and $C_{ij}$ for
the probability that the saved forest connects $i$ and $j$.
Here $Z$ is the total original forest weight, $w(F)$ is the product of
the selected edge weights and $\pi(F)$ is the component partition.
The theorem names below are in `Forest.Multigraph` unless qualified.

## Section 3 · Joint generating function

For arbitrary finite nonnegative pin weights `p : V → ℝ≥0∞`,
[`joint_generating_function`](PinComponents.lean) proves

$$
\mathbb E\prod_i\left(\frac{D_i}{D_i+p_i}\right)^{N_i}
=\frac{Z}{\sum_F w(F)\prod_{A\in\pi(F)}(1+\sum_{i\in A}p_i)}.
$$

[PinTransform.lean](PinTransform.lean) gives `marked_transform`, which
multiplies each history term by any extended nonnegative function of the
saved labels and each numerator term by the same function of the forest.
It uses the released normalization with a new boundary vertex
initially finished. [PinHeaps.lean](PinHeaps.lean) identifies the heaps
avoiding that vertex. `pinned_partition` evaluates the denominator by
choosing at most one pin per connected component.

[`connection_output`](TwoPins.lean) identifies $C_{ij}$ with the probability
of connectivity in the actual output. For distinct vertices,
[`count_product`](CountMoment.lean) proves the mixed second moment
and [`count_covariance`](CountCovariance.lean) proves convergence of the
centered real sum to $D_iD_j C_{ij}$. The proof takes limits of nonnegative
finite differences.

## Sections 3–4 · Skipping and occupation

Start at $v$ by moving it to the front of the order. The following
results use no pins.

- `Forest.Network.Undirected.skip_law` identifies skipped counts with full
  counts conditioned on one draw at $v$, with that draw removed.
  [`skipped_mean`](SkipCost.lean) proves that skipping saves $D_i C_{iv}$
  expected draws at $i$, including $i=v$.
- `Forest.Network.roundEquiv` splits each full word at the first singleton
  pop into a first round and a skipped word. `Forest.Network.round_total`
  proves that finite first rounds have total mass one.
- [`first_round_draws` and `first_round_occupation`](RoundMean.lean)
  give mean first-round count $D_i C_{iv}$ and mean occupation $C_{iv}$
  when each draw contributes its mean holding time $1/D_i$.
- For $i\ne v$, [`first_round_hit`](RoundHit.lean) gives hit probability
  $C_{iv}$. The stronger [`first_round_geometric`](RoundCounts.lean)
  gives the probability of exactly $n+1$ draws at $i$ as
  $C_{iv}(1-1/D_i)^n/D_i$ for every natural $n$. This includes $i=v$
  and vertices with zero hit probability.

The occupation statements aggregate over arriving paths. Random exponential
clocks, the continuous-time joint Laplace identity, individual labelled path
events, occupation with nonzero pins, contraction, implementation and
resource bounds are outside these proofs.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
