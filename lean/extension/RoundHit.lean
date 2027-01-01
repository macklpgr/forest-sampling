import SkipTransform

/-! Probability of reaching a vertex in a first round with no finished
vertices. A visit is observed on the actual tape as a draw at that vertex. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network Pin Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
  (o : Order V) (i v : V)

theorem round_miss (ne : i ≠ v) :
    (∑' r : G.network.FirstRound o v, if number r.val i = 0 then
      G.network.probability r.val else 0) + G.connection i v = 1 := by
  have mass := G.network.round_total o v
  have lim := one_draw_limit (fun r : G.network.FirstRound o v => G.network.probability r.val)
    (fun r => number r.val i + 1) (by rw [mass]; simp)
    (G.network.nonzero i) (G.network.bounded i)
  have add := lim.add (ENNReal.Tendsto.mul_const (b := G.connection i v)
    (fraction_large one_ne_zero ENNReal.one_ne_top) (.inl one_ne_zero))
  have eq (k : ℕ) := G.round_transform o i v k ne (by simp)
  unfold roundTransform at eq
  simp only [Nat.add_sub_cancel,Nat.succ_le_succ_iff,Nat.le_zero,one_mul,eq] at add
  exact tendsto_nhds_unique add tendsto_const_nhds

/-- The vertex hit law, summed over all possible arriving paths. -/
theorem first_round_hit (ne : i ≠ v) :
    (∑' r : G.network.FirstRound o v, if 0 < number r.val i then
      G.network.probability r.val else 0) = G.connection i v := by
  have h := G.round_miss o i v ne
  have fin := ENNReal.add_ne_top.mp (h.symm ▸ ENNReal.one_ne_top :
    (∑' r : G.network.FirstRound o v, if number r.val i = 0 then G.network.probability r.val
      else 0) + G.connection i v ≠ ⊤)
  apply (ENNReal.add_right_inj fin.1).mp
  rw [h,← tsum_add,← G.network.round_total o v]
  apply tsum_congr
  intro r
  cases number r.val i <;> simp

set_option pp.fullNames true
#print axioms Forest.Multigraph.first_round_hit

end
end Forest.Multigraph
