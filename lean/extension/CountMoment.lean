import CountDifferences

/-! Pass to the zero-pin limit using monotone convergence on histories.
No moment of the counts is assumed finite. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network Pin Filter
open scoped ENNReal Topology

theorem Pin.weighted_limit {α : Type} (w : α → ℝ≥0∞) (f : α → ℕ → ℝ≥0∞)
    (g : α → ℝ≥0∞) (fw : ∀ x, w x ≠ ⊤)
    (mono : ∀ x, Monotone (f x)) (lim : ∀ x, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∑' x, w x * f x n) atTop (𝓝 (∑' x, w x * g x)) :=
  monotone_tsum_limit (fun x n => w x * f x n) _
    (fun x _ _ h => mul_le_mul_right (mono x h) _)
    (fun x => ENNReal.Tendsto.const_mul (lim x) (.inr (fw x)))

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
  (o : Order V) (i j : V)

theorem history_finite (r : G.network.Histories o) : G.network.probability r.val ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [← G.network.normalized o]
    exact le_tsum (f := fun h : G.network.Histories o => G.network.probability h.val) _)

theorem pair_limit :
    Tendsto (fun k => G.pairTransform i j (stepSize k) (stepSize k) o) atTop (𝓝 1) := by
  have h : (∑' r : G.network.Histories o, G.network.probability r.val * 1) = 1 := by
    simpa only [mul_one] using G.network.normalized o
  conv_rhs => rw [← h]
  unfold pairTransform
  apply weighted_limit _ _ (fun _ => 1) (G.history_finite o)
  · intro r u v le
    exact mul_le_mul' (response_mono _ _ le) (response_mono _ _ le)
  · intro r
    have lim (x : V) := response_limit (G.network.nonzero x) (G.network.bounded x) (number r.val x)
    simpa only [one_mul] using ENNReal.Tendsto.mul (lim i) (by simp) (lim j) (by simp)

theorem mixed_limit :
    Tendsto (fun k => G.mixedSlope o i j (stepSize k) (stepSize k)) atTop
      (𝓝 (∑' r : G.network.Histories o, G.network.probability r.val *
        (((number r.val i : ℝ≥0∞) / G.network.D i) * ((number r.val j : ℝ≥0∞) / G.network.D j)))) := by
  unfold mixedSlope
  apply weighted_limit _ _ _ (G.history_finite o)
  · intro r u v le
    exact mul_le_mul' (slope_mono _ _ le) (slope_mono _ _ le)
  · intro r
    have lim (x : V) := slope_limit (G.network.nonzero x) (G.network.bounded x) (number r.val x)
    have ft (x : V) : (number r.val x : ℝ≥0∞) / G.network.D x ≠ ⊤ := by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr (G.network.nonzero x))
    exact ENNReal.Tendsto.mul (lim i) (.inr (ft j)) (lim j) (.inr (ft i))

theorem normalized_mixed (ne : i ≠ j) :
    (∑' r : G.network.Histories o, G.network.probability r.val *
      (((number r.val i : ℝ≥0∞) / G.network.D i) * ((number r.val j : ℝ≥0∞) / G.network.D j))) =
        1 + G.connection i j := by
  have add : Tendsto (fun k => 1 + stepSize k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add step_size_limit
  have sq := ENNReal.Tendsto.mul add (by simp) add (by simp)
  have left := ENNReal.Tendsto.mul sq (.inl (by simp)) (G.mixed_limit o i j) (.inr (by simp))
  have right := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add
    (ENNReal.Tendsto.const_mul (a := G.connection i j) (G.pair_limit o i j) (.inl one_ne_zero))
  have eq := fun k => G.mixed_slope o i j (stepSize k) (stepSize k) ne
    (step_size_pos k) (step_size_finite k) (step_size_pos k) (step_size_finite k)
  simp only [eq,one_mul,mul_one] at left right
  exact tendsto_nhds_unique left right

/-- The mixed second moment of the two actual departure counts. -/
theorem count_product (ne : i ≠ j) :
    (∑' r : G.network.Histories o, G.network.probability r.val *
      ((number r.val i : ℝ≥0∞) * (number r.val j : ℝ≥0∞))) =
    G.network.D i * G.network.D j * (1 + G.connection i j) := by
  rw [← G.normalized_mixed o i j ne,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro r
  rw [mul_left_comm (G.network.D i * G.network.D j),mul_mul_mul_comm (G.network.D i) (G.network.D j),
    ENNReal.mul_div_cancel (G.network.nonzero i) (G.network.bounded i),
    ENNReal.mul_div_cancel (G.network.nonzero j) (G.network.bounded j)]

set_option pp.fullNames true
#print axioms Forest.Multigraph.count_product
end
end Forest.Multigraph
