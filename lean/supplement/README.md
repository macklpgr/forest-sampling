# Exact sampling of unrooted forests in Lean

This companion proves the sampling law in *Exact sampling of unrooted forests*
for **finite loopless undirected multigraphs with finite nonnegative weights**.
An input supplies two distinct endpoints and a weight for each edge label.
Parallel edges and isolated vertices are allowed. The start order is any
duplicate-free list of all vertices.

[GraphSampling.lean](GraphSampling.lean) gives the bijection, output law and
count laws. [GraphCost.lean](GraphCost.lean) proves the expected number of
instructions. [Multigraph.lean](Multigraph.lean) supplies the endpoint-based
input type and the uniform case. [Audit.lean](Audit.lean) ends with three
checked examples of how to apply the results using only graph and order data.

| Quantity | Lean result |
|---|---|
| Total probability of finite first-termination histories | One |
| Probability of saving exactly the edge set F | Zero if cyclic, otherwise the product of its edge weights divided by the sum of those products over all forests |
| Uniform case | Every acyclic label set has probability one divided by the number of such sets |
| Output and erasures | The output is independent of the erasure heap and of the entire count vector |
| Draws at v | Geometric on the positive integers with probability of n+1 equal to `(1 - 1/D_v)^n / D_v` and mean `D_v` |
| Expected total draws | Vertex count plus twice the sum of edge weights, hence `n + 2m` for unit weights |

Here `D_v` is one plus the sum of the incident weights at v. The cost
statement counts draws, without making a claim about machine instructions
or wall-clock execution time.

## Replay

Use Lean 4.37.1 and a prebuilt Mathlib v4.37.1 package tree. The replay used
Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Run

```sh
./replay.sh /absolute/path/to/.lake/packages
```

The argument is the directory containing the built Mathlib and dependency
package directories. Set `LEAN_BIN` to an absolute path to the matching
executable if needed. The script runs Lean at low priority with one worker
and warnings as errors. It assembles the sources in dependency order into
four temporary modules, removing only the local import lines and collecting
the Mathlib imports. It reads no previously compiled proof files from this
directory. The script makes no installations or network requests.

[audit.txt](audit.txt) records the replay and the dependencies
of the 70 declarations in [Audit.lean](Audit.lean). The only reported axioms
are `propext`, `Classical.choice` and `Quot.sound`.

## What Lean checks

A word records the vertex of each draw and its edge label or pop. The machine
checks the current tip, incident labels and first termination. Each word has
the product of the normalized instruction weights. [Saved.lean](Saved.lean)
reads the output directly from these letters. It keeps the surviving prefix
after erasures and commits the labels of the completed path when a round ends.
This procedure uses no forest index, erasure catalogue or guessed orientation.

The forest type is a finite **set of edge labels** satisfying the deletion
criterion for acyclicity. Deleting any selected label must disconnect its
endpoints within the selected set. In particular a pair of parallel labels
cannot both belong to a forest. Vertices are retained throughout, including
isolated ones. The empty forest has weight one. Zero-weight edges are allowed
and have zero mass when selected.

The graph-level proofs construct the forest and cycle catalogues used by
the abstract walk theorems. They establish the correspondence of raw words
with local histories and discharge normalization for both the ordinary and
skipped walks. For the marginal count at v the proof moves v to the front of
the order, reorients the same edge set toward the new least roots, and proves
that the weight product is unchanged.

The formalization covers the mathematics of the labelled instruction walk.
The random-bit generator, Python implementation, contraction sampler,
word-operation and storage bounds, joint generating function and occupation
formula are outside its scope.

## Graph construction

The main declarations below are in `Forest.Network`. For an input
`G : Forest.Multigraph V E`, the network is `G.network`. Apply its theorems
through `G.undirected`, for example `G.undirected.output o s` for order o
and edge set s. A default enumeration is available as `Order.defaultOrder V`.

| Argument | Files and declarations |
|---|---|
| Represent edges, walks and acyclicity | [Endpoints](Endpoints.lean), [Multigraph](Multigraph.lean) |
| The descendants of a vertex form a cut across its parent edge. This rules out cycles and proves uniqueness of the least-root orientation. | [Rooted.acyclic, Rooted.unique, Rooted.weight](Branches.lean) |
| Choose arrows along shortest routes to least vertices. An omitted edge would have a bypass in the selected forest. | [orient_exists, Undirected.recover](Shortest.lean) |
| Every plan of saved paths determines an oriented forest with least roots. | [Plan.ordered, all_forests](PlanOrder.lean) |
| Identify a cycle up to rotation by the partial outgoing label map. A separate flag distinguishes a dimer from a two-cycle on the same label. | [Undirected.all_pieces](CycleModel.lean), [Undirected.names](GraphCatalogue.lean) |
| Construct the full and skipped catalogues and prove that reorientation preserves all label weights. | [Undirected.catalogue, Undirected.reorient](GraphCatalogue.lean) |
| Extract the actual saved labels and identify them with the forest in the bijection. | [Decoded.saved](Saved.lean), [Undirected.saved_output, Undirected.joint](GraphSampling.lean) |
| Sum the count expectations over vertices, then count each label at its two distinct endpoints. | [Undirected.expectation, Undirected.cost, Undirected.unit_cost](GraphCost.lean) |

## Walk and heap proofs

Names in the following table are under `Forest` or `Forest.Network`.

| Result | Main declarations | Argument |
|---|---|---|
| Total probability of termination | [Machine.absorption](Absorption.lean), [Live.pop_rank](Position.lean), [Network.terminate](Concrete.lean) | Finite-length truncations have mass at most one. A state minimizing eventual absorption probability cannot have value below one, since a positive-probability pop decreases a natural rank. |
| Local certificates give legal words | [Grow](Advance.lean), [cycle_return](EraseSound.lean), [save_sound](SaveSound.lean), [valid_blocks](Soundness.lean) | Replay a waiting prefix, insert a return segment, and resume at the same position. An active save ends on first contact with a finished vertex or at a singleton stop. |
| Unique decoding | [Cut.unique](Cut.lean), [Decoded.unique](Decode.lean), [raw_injective](Identification.lean) | The first letter that does not push a new vertex determines the boundary. The successor position identifies a save or the exact surviving prefix after erasure. |
| Every legal word has a certificate | [Build](Catalogue.lean), [Build.skip, Build.stop, Build.attach](BuildSave.lean), [Build.erase](BuildErase.lean), [build_word](Completeness.lean) | Remove one instruction at a time. Keep only the final saved paths in a plan. Reinsert ordinary cycles and dimers from the erasure catalogue. |
| Transfer to the sampler | [catalogue_code](Completeness.lean), [Code.normalized](Bridge.lean), [Catalogue.bijection](Theorems.lean) | Change the summation index from the machine's accepted words to local certificates, then to pairs of a forest and an allowed heap. |
| Laws for a supplied catalogue | [Catalogue.output, independence, counts, vector_independence, geometric and mean](Theorems.lean) | The probability of forest b is its parent-weight product divided by their sum. For n ≥ 0 the probability of n+1 draws at v is `(1 - 1/D_v)^n / D_v`. The mean is `D_v`. |

The underlying queue and summation results are under `Forest.Pieces` and
`Forest.Pieces.Turns`.

| Result | Main declarations |
|---|---|
| Equality of vertex queues is exactly equivalence by disjoint swaps | [Swap.same, Same.swap, Ready.extract](Queue.lean) |
| The legal chronological erasure order is unique | [exposed, exists_record, Record.unique](Replay.lean), [first_cycle, extend_to_erase](Orbit.lean) |
| Departure order and waiting arrows are conserved at every vertex | [Record.expand](Travel.lean), [Travel.conserve](Tape.lean), [runEquiv](Runs.lean) |
| Inverse maps between local certificates and queue replay | [Blocks.lift](Blocks.lean), [Record.spell, stackEquiv](Bijection.lean), [Ordered.save_cases, dimer_split](Stopping.lean) |
| A dimer contributes one edge weight and two denominators | [Run.factor](Weights.lean), [Blocks.price_eq](RawWeights.lean), [Letters.dimer, Letters.correct](Letters.lean), [Letters.factor, Letters.factor_skip](StackLaw.lean) |
| Geometric count law by a first-visit decomposition | [Tip.least, Tip.unique, cut_bijective](Renewal.lean), [stage_next, geometric, mean](Laws.lean), [count_event](Sampler.lean) |

The last row uses an alternative to the pin argument in the paper. A heap
meeting v splits at the minimal prefix containing its first piece at v.
This gives a common ratio for successive count masses. The skipped sampler
identifies the probability of zero erasures there. Infinite sums use the
extended nonnegative reals.

## Optional independent Python check

Run against the companion implementation with Python 3 and assertions enabled.

```sh
nice -n 15 python3 -B inverse_check.py /absolute/path/to/forest.py
```

[inverse_check.py](inverse_check.py) enumerates forest and heap pairs and
constructs each inverse tape. It checks the denominators requested by the
sampler, full consumption of the tape, uniqueness within each case, output
labels, counts and the exact weight identity by integer cross multiplication.
It uses one ticket per distinct action and the interval width as multiplicity.

[inverse-output.txt](inverse-output.txt) records **27,023** inverse replays
and **4,324** dimer closures where the incoming edge waited through other
instructions. Examples include the empty graph, a singleton, a triangle with
a parallel pair, a square and a disconnected graph. The bounds of six or
eight erased instructions make these finite tests.

SHA-256 of the [v1.0.0 inputs](https://github.com/macklpgr/forest-sampling/tree/v1.0.0) used for the checks. The revised manuscript adds proof details and references. The sampler is unchanged.

```text
020acce1173ca8e77fc21697f8a8743d272c7471174c62dec854b5128e1186c2  paper/main.tex
920bbf1b42527e88aec23323ceefd23a2ac2045f4dd18114b4f631f1cecf2be8  forest.py
```

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
