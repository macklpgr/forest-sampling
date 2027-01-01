import Multigraph
import Theorems
import StackLaw
import Stopping

open Forest Forest.Pieces Forest.Pieces.Turns

#print axioms Forest.Pieces.Swap.same
#print axioms Forest.Pieces.Same.swap
#print axioms exposed
#print axioms exists_record
#print axioms Record.unique
#print axioms first_cycle
#print axioms extend_to_erase
#print axioms Travel.conserve
#print axioms Blocks.lift
#print axioms Blocks.unique
#print axioms Record.spell
#print axioms stackEquiv
#print axioms StackRun.draws_eq
#print axioms Ordered.next_start
#print axioms Ordered.save_cases
#print axioms dimer_split
#print axioms Letters.dimer
#print axioms Letters.correct
#print axioms Letters.factor
#print axioms Letters.factor_skip
#print axioms Letters.forest_law
#print axioms Letters.independent_output
#print axioms Letters.independent_vector
#print axioms cut_bijective
#print axioms stage_next
#print axioms Letters.geometric_count
#print axioms Letters.mean_count
#print axioms Forest.Machine.absorption
#print axioms Forest.Live.pop_rank
#print axioms Forest.Network.terminate
#print axioms Forest.Network.normalized_words
#print axioms Forest.Network.sound
#print axioms Forest.Network.raw_injective
#print axioms Forest.Network.build_word
#print axioms Forest.Network.catalogue_code
#print axioms Forest.Network.Catalogue.normalization
#print axioms Forest.Network.Catalogue.bijection
#print axioms Forest.Network.Catalogue.output
#print axioms Forest.Network.Catalogue.independence
#print axioms Forest.Network.Catalogue.counts
#print axioms Forest.Network.Catalogue.vector_independence
#print axioms Forest.Network.Catalogue.geometric
#print axioms Forest.Network.Catalogue.mean
#print axioms Forest.Network.Rooted.acyclic
#print axioms Forest.Network.Rooted.unique
#print axioms Forest.Network.Rooted.weight
#print axioms Forest.Network.orient_exists
#print axioms Forest.Network.Plan.ordered
#print axioms Forest.Network.all_forests
#print axioms Forest.Network.Undirected.all_pieces
#print axioms Forest.Network.Undirected.names
#print axioms Forest.Network.Undirected.catalogue
#print axioms Forest.Network.Undirected.reorient
#print axioms Forest.Network.Decoded.saved
#print axioms Forest.Network.Undirected.pairs
#print axioms Forest.Network.Undirected.joint
#print axioms Forest.Network.Undirected.saved_output
#print axioms Forest.Network.Undirected.acyclic_output
#print axioms Forest.Network.Undirected.output
#print axioms Forest.Network.Undirected.independent_heap
#print axioms Forest.Network.Undirected.independent_counts
#print axioms Forest.Network.Undirected.geometric
#print axioms Forest.Network.Undirected.mean
#print axioms Forest.Network.Undirected.expectation
#print axioms Forest.Network.Undirected.unit_cost
#print axioms Forest.Network.Undirected.cost
#print axioms Forest.Multigraph.undirected
#print axioms Forest.Network.partition_finite
#print axioms Forest.Network.partition_pos
#print axioms Forest.Network.Undirected.uniform

/- A check of the public statements using only endpoint and weight data. -/
noncomputable section
open Classical
open scoped ENNReal
variable {V E : Type} [Fintype V] [Fintype E]
  (G : Forest.Multigraph V E) (o : Forest.Network.Order V)

example (s : Finset E) :
    (∑' r : G.network.Histories o,
      if G.network.out o r.val = s then G.network.probability r.val else 0) =
    if G.network.Acyclic s then (∏ e ∈ s, G.weight e) / G.network.partition else 0 :=
  G.undirected.output o s

example (v : V) :
    (∑' r : G.network.Histories o, (Forest.Network.number r.val v : ℝ≥0∞) *
      G.network.probability r.val) = G.network.D v :=
  G.undirected.expectation o v

example (ends : E → V × V) (ne : ∀ e, (ends e).1 ≠ (ends e).2) :
    let N := (Forest.Multigraph.unit ends ne).network
    (∑' r : N.Histories o, (r.val.length : ℝ≥0∞) * N.probability r.val) =
      (Fintype.card V : ℝ≥0∞) + 2 * (Fintype.card E : ℝ≥0∞) :=
  (Forest.Multigraph.unit ends ne).undirected.unit_cost o (fun _ => rfl)
end
