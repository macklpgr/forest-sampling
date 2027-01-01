import PinHeaps

/-! Apply the released normalization with the boundary initially finished.
Only the heap is transported. The forest on the enlarged graph is summed out. -/
namespace Forest
noncomputable section
open Classical Network Pieces Pieces.Turns
open scoped ENNReal
variable {V E : Type} [Fintype V] [Fintype E]

theorem Network.Undirected.skipped_partition {N : Network V E} (U : N.Undirected)
    (o : Order V) (v : V) :
    N.D v * (∏ x, (N.D x)⁻¹) * N.pieces.stage v (U.letters.q N.weight N.D) 0 =
    N.partition⁻¹ := by
  let c := U.skipped o v
  let a := U.parent (o.first v)
  have norm := U.letters.skipped_norm N.weight N.D a a c.all c.frozen_root
    c.frozen_stop (fun _ => rfl) (N.nonzero v) (N.bounded v) c.normalization
  have h := skipped_mass _ _ c.all c.frozen_root norm
  have prices (b : N.Unrooted) : Letters.base N.weight N.D a b =
      (∏ x, (N.D x)⁻¹) * ∏ e ∈ b.val, N.weight e := by
    exact congrArg ((∏ x, (N.D x)⁻¹) * ·) (U.edge_weight (o.first v).inj b)
  simp only [prices,ENNReal.tsum_mul_left] at h
  apply ENNReal.eq_inv_of_mul_eq_one_left
  unfold Network.partition
  rw [← h] -- rearrange the normalizing factors
  ac_rfl

namespace Multigraph
open Pin

variable (G : Multigraph V E) (o : Order V) (p : V → ℝ≥0∞) (hp : ∀ x, p x ≠ ⊤)

theorem Pin.inverse_partition :
    (∏ x, (G.network.D x)⁻¹ * tilt G p x) *
      (∑' H : G.network.pieces.Heap, mass (priceCycle G) H *
        ∏ x, tilt G p x ^ (H.queue x).length) = (G.pinned p hp).network.partition⁻¹ := by
  let A := G.pinned p hp
  have norm := A.undirected.skipped_partition (Order.defaultOrder _) none
  rw [Fintype.prod_option,← mul_assoc,ENNReal.mul_inv_cancel (A.network.nonzero _)
    (A.network.bounded _),one_mul] at norm
  refine Eq.trans ?_ norm
  simp only [scaled G p hp,← scale_heap G p hp]
  unfold Pieces.stage
  rw [← (heapEquiv G p hp).tsum_eq]
  rfl

/-- A test function of the actual saved labels can be carried through the
joint transform. This includes arbitrary output events and the constant one. -/
theorem marked_transform (f : Finset E → ℝ≥0∞) :
    (∑' r : G.network.Histories o, f (G.network.out o r.val) * G.network.probability r.val *
      ∏ x, (G.network.D x / (G.network.D x + p x)) ^ number r.val x) =
    (∑' b : G.network.Unrooted, f b.val * ∏ e ∈ b.val, G.network.weight e) /
      (G.pinned p hp).network.partition := by
  let w := fun b : G.network.Unrooted => f b.val * ∏ e ∈ b.val, G.network.weight e
  let q := fun H : G.network.pieces.Heap =>
    mass (priceCycle G) H * ∏ x, tilt G p x ^ (H.queue x).length
  let k := ∏ x, (G.network.D x)⁻¹ * tilt G p x
  have value : k * ∑' H, q H = (G.pinned p hp).network.partition⁻¹ :=
    Pin.inverse_partition G p hp
  rw [div_eq_mul_inv,← value,mul_left_comm,← product_mass w q,
    ← ENNReal.tsum_mul_left,← (G.undirected.pairs o).tsum_eq]
  apply tsum_congr
  intro r
  rw [G.undirected.saved_output o r]
  simp only [G.undirected.counts o r]
  have joint := G.undirected.joint o (G.undirected.pairs o r).1 (G.undirected.pairs o r).2
  rw [Prod.mk.eta,Equiv.symm_apply_apply] at joint
  rw [joint]
  simp only [w,q,k,tilt,pow_succ,Finset.prod_mul_distrib]
  ac_rfl

/-- Section 3, discrete count transform with the denominator given by the
forest sum of the graph with one additional boundary vertex. -/
theorem joint_transform :
    (∑' r : G.network.Histories o, G.network.probability r.val *
      ∏ x, (G.network.D x / (G.network.D x + p x)) ^ number r.val x) =
    G.network.partition / (G.pinned p hp).network.partition := by
  simpa only [one_mul,Network.partition] using G.marked_transform o p hp (fun _ => 1)

set_option pp.fullNames true
#print axioms Forest.Multigraph.marked_transform
#print axioms Forest.Multigraph.joint_transform

end Multigraph
end
end Forest
