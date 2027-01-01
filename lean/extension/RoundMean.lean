import OpeningRound
import SkipCost

/-! Expected occupation at each vertex of an unpinned first round. -/
namespace Forest
noncomputable section
open Classical Network Pieces.Turns
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E]

namespace Network
variable (N : Network V E) (o : Order V) (v i : V)

theorem skip_total : (∑' r : N.SkipWords o v, N.probability r.val) = 1 :=
  N.normalized_words _

omit [Fintype V] in
/-- The two tapes concatenate, so their probabilities multiply. -/
theorem round_product (f g : Tape V E → ℝ≥0∞) (h : Tape V E → ℝ≥0∞)
    (split : ∀ a : N.FirstRound o v, ∀ r : N.SkipWords o v,
      h (a.val ++ r.val) = f a.val * g r.val) :
    (∑' r : N.Histories (o.first v), N.probability r.val * h r.val) =
      (∑' a : N.FirstRound o v, N.probability a.val * f a.val) *
      (∑' r : N.SkipWords o v, N.probability r.val * g r.val) := by
  rw [← (N.roundEquiv o v).tsum_eq,← product_mass]
  apply tsum_congr
  rintro ⟨a,r⟩
  change N.probability (a.val ++ r.val) * h (a.val ++ r.val) = _
  rw [split a r]
  unfold probability
  rw [price_append,mul_mul_mul_comm]

theorem round_total : (∑' a : N.FirstRound o v, N.probability a.val) = 1 := by
  have eq := N.round_product o v (fun _ => 1) (fun _ => 1) (fun _ => 1) (by simp)
  simpa only [mul_one,N.normalized,N.skip_total] using eq.symm

theorem split_mean :
    (∑' a : N.FirstRound o v, N.probability a.val * (number a.val i : ℝ≥0∞)) +
    (∑' r : N.SkipWords o v, N.probability r.val * (number r.val i : ℝ≥0∞)) =
    ∑' r : N.Histories (o.first v), N.probability r.val * (number r.val i : ℝ≥0∞) := by
  rw [← (N.roundEquiv o v).tsum_eq]
  let f := fun a : N.FirstRound o v => N.probability a.val
  let g := fun r : N.SkipWords o v => N.probability r.val
  let u := fun a : N.FirstRound o v => f a * (number a.val i : ℝ≥0∞)
  let w := fun r : N.SkipWords o v => g r * (number r.val i : ℝ≥0∞)
  have h : (∑' a, u a) + (∑' r, w r) =
      (∑' a, u a) * (∑' r, g r) + (∑' a, f a) * (∑' r, w r) := by
    rw [show (∑' r, g r) = 1 from N.skip_total o v,
      show (∑' a, f a) = 1 from N.round_total o v,mul_one,one_mul]
  refine h.trans ?_
  rw [← product_mass,← product_mass,← tsum_add]
  apply tsum_congr
  rintro ⟨a,r⟩
  change u a * g r + f a * w r =
    N.probability (a.val ++ r.val) * (number (a.val ++ r.val) i : ℝ≥0∞)
  simp only [u,w,f,g,probability,price_append,number,List.map_append,List.count_append,
    Nat.cast_add]
  ring

end Network

namespace Multigraph
variable (G : Multigraph V E) (o : Order V) (v i : V)

/-- Section 4, p = 0. Expected draws in the first round, including the
initial vertex and all draws on paths later erased. -/
theorem first_round_draws :
    (∑' a : G.network.FirstRound o v, G.network.probability a.val * (number a.val i : ℝ≥0∞)) =
      G.network.D i * G.connection i v := by
  have eq := G.network.split_mean o v i
  have full := G.undirected.expectation (o.first v) i
  have h := G.skipped_mean o i v
  have fin : (∑' r : G.network.SkipWords o v, G.network.probability r.val *
      (number r.val i : ℝ≥0∞)) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (h.symm ▸ G.network.bounded i : _ + _ ≠ ⊤)).1
  apply (ENNReal.add_left_inj fin).mp
  rw [eq,add_comm,h]
  refine (tsum_congr ?_).trans full
  intro r
  exact mul_comm _ _

/-- Sum of the mean holding times at i in the unpinned first round. -/
theorem first_round_occupation :
    (∑' a : G.network.FirstRound o v, G.network.probability a.val *
      ((number a.val i : ℝ≥0∞) / G.network.D i)) = G.connection i v := by
  simp only [div_eq_mul_inv,← mul_assoc,ENNReal.tsum_mul_right,G.first_round_draws]
  rw [mul_comm (G.network.D i),mul_assoc,
    ENNReal.mul_inv_cancel (G.network.nonzero i) (G.network.bounded i),mul_one]

set_option pp.fullNames true
#print axioms Forest.Network.round_total
#print axioms Forest.Multigraph.first_round_draws
#print axioms Forest.Multigraph.first_round_occupation
end Multigraph
end
end Forest
