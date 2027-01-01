import CountCovariance
import SkipLaw
import OneDraw

/-! The mean saving from starting with a finished vertex. A difference
quotient at i weights each history by its draw count there. A growing pin
at j then selects the histories with exactly one draw at j. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network Pin Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
  (o : Order V) (i j : V)

def countWeight (r : G.network.Histories o) :=
  G.network.probability r.val * ((number r.val i : ℝ≥0∞) / G.network.D i)

theorem countWeight_total : (∑' r, G.countWeight o i r) = 1 := by
  unfold countWeight
  simp only [div_eq_mul_inv,← mul_assoc,ENNReal.tsum_mul_right]
  have eq : (∑' r : G.network.Histories o, G.network.probability r.val *
      (number r.val i : ℝ≥0∞)) = G.network.D i := by
    refine (tsum_congr ?_).trans (G.undirected.expectation o i)
    intro r; exact mul_comm _ _
  rw [eq,ENNReal.mul_inv_cancel (G.network.nonzero i) (G.network.bounded i)]

theorem weighted_transform (ne : i ≠ j) (b : ℝ≥0∞) (fb : b ≠ ⊤) :
    (1+b)*(∑' r : G.network.Histories o, G.countWeight o i r *
      response (G.network.D j) b (number r.val j)) + b/(1+b)*G.connection i j = 1 := by
  let w := fun r : G.network.Histories o =>
    G.network.probability r.val * response (G.network.D j) b (number r.val j)
  have fw (r) : w r ≠ ⊤ := by
    apply ENNReal.mul_ne_top (G.history_finite o r)
    unfold response
    apply ENNReal.pow_ne_top
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (G.network.bounded _) (ENNReal.inv_ne_top.mpr
      (by simp [G.network.nonzero]))
  have limPair : Tendsto (fun k => G.pairTransform i j (stepSize k) b o)
      atTop (𝓝 (G.pairTransform i j 0 b o)) := by
    have h := weighted_limit w (fun r k => response (G.network.D i) (stepSize k) (number r.val i))
      (fun _ => 1) fw (fun _ => response_mono ..)
      (fun _ => response_limit (G.network.nonzero i) (G.network.bounded i) _)
    simp only [pairTransform,response_zero,one_mul]
    simpa only [w,mul_one,mul_assoc,mul_comm (response (G.network.D j) b _)] using h
  have limSlope : Tendsto (fun k => G.firstSlope o i j (stepSize k) b)
      atTop (𝓝 (∑' r : G.network.Histories o, G.countWeight o i r *
        response (G.network.D j) b (number r.val j))) := by
    have h := weighted_limit w (fun r k => slope (G.network.D i) (stepSize k) (number r.val i))
      (fun r => (number r.val i : ℝ≥0∞) / G.network.D i) fw (fun _ => slope_mono ..)
      (fun _ => slope_limit (G.network.nonzero i) (G.network.bounded i) _)
    simpa only [w,firstSlope,countWeight,mul_assoc,mul_comm (response (G.network.D j) b _)] using h
  have fb' : 1+b ≠ ⊤ := by simp [fb]
  have add : Tendsto (fun k => 1 + stepSize k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add step_size_limit
  have scale := ENNReal.Tendsto.mul_const (b := 1+b) add (.inr fb')
  have lim := (ENNReal.Tendsto.mul scale (.inl (by simp))
    limSlope (.inr (by simpa using fb'))).add
      (ENNReal.Tendsto.const_mul (a := b*G.connection i j) limPair
        (.inr (ENNReal.mul_ne_top fb (G.connection_finite i j))))
  have eq (k : ℕ) := G.first_slope o i j (stepSize k) b ne
    (step_size_pos k) (step_size_finite k) fb
  have base : G.pairTransform i j 0 b o = (1+b)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    rw [mul_comm]
    simpa only [add_zero,one_mul,zero_mul] using G.pair_transform i j 0 b o ne (by simp) fb
  simp only [eq,one_mul,base] at lim
  rw [div_eq_mul_inv,mul_right_comm b]
  exact tendsto_nhds_unique lim tendsto_const_nhds

theorem one_draw_weight (ne : i ≠ j) :
    G.network.D j * (∑' r : G.network.Histories o,
      if number r.val j = 1 then G.countWeight o i r else 0) + G.connection i j = 1 := by
  refine extract_one (G.countWeight o i) (fun r => number r.val j) _
    (G.countWeight_total o i) ?_ (G.network.nonzero j) (G.network.bounded j) ?_
  · intro r
    rw [G.undirected.counts o r]
    exact Nat.succ_pos _
  · intro k
    exact G.weighted_transform o i j ne k (by simp)

omit [Fintype V] in
theorem connection_self : G.connection i i = 1 := by
  have h : G.linkedWeight i i = G.network.partition := by
    simp [linkedWeight,Linked.refl,Network.partition,tsum_fintype]
  rw [connection,h,ENNReal.div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one
    G.network.partition_pos)) G.network.partition_finite]

/-- The expected count at i with j initially finished, plus the exact
saving, is the full mean. The case i = j is included. -/
theorem skipped_mean :
    (∑' r : G.network.SkipWords o j, G.network.probability r.val *
      (number r.val i : ℝ≥0∞)) + G.network.D i * G.connection i j = G.network.D i := by
  have law := G.undirected.skip_law o j (fun n => (n i : ℝ≥0∞))
  rw [law]
  by_cases ne : i = j
  · subst j; simp [G.connection_self]
  have eq := congrArg (G.network.D i * ·) (G.one_draw_weight o i j ne)
  simp only [mul_add,mul_one] at eq
  refine Eq.trans ?_ eq
  congr 1
  rw [mul_left_comm (G.network.D i)]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro r
  by_cases h : number r.val j = 1
  · simp only [h,ne,↓reduceIte,countWeight,mul_left_comm (G.network.D i)
      (G.network.probability r.val),ENNReal.mul_div_cancel (G.network.nonzero i)
      (G.network.bounded i)]
  · simp [h]

set_option pp.fullNames true
#print axioms Forest.Multigraph.skipped_mean

end
end Forest.Multigraph
