import RoundMean

/-! Extract the coefficient of a single draw at the skipped vertex,
retaining a variable for the count at a second vertex. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network Pin Filter
open scoped ENNReal Topology

theorem Pin.single_limit {α : Type} (w : α → ℝ≥0∞) (n : α → ℕ)
    (total : (∑' x, w x) ≠ ⊤) (pos : ∀ x, 1 ≤ n x)
    {D : ℝ≥0∞} (nz : D ≠ 0) (ft : D ≠ ⊤) :
    Tendsto (fun k : ℕ => (1+(k : ℝ≥0∞))*(∑' x, w x * response D k (n x))) atTop
      (𝓝 (D * ∑' x, if n x = 1 then w x else 0)) := by
  have lim := ENNReal.Tendsto.mul (rate_limit nz ft) (.inl nz)
    (one_draw_limit w n total nz ft) (.inr ft)
  have iff (x) : n x ≤ 1 ↔ n x = 1 := ⟨fun h => le_antisymm h (pos x),le_of_eq⟩
  simp only [iff] at lim
  apply lim.congr'
  apply Eventually.of_forall
  intro k
  dsimp only
  rw [mul_assoc,← ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro x
  rw [mul_left_comm,response,← pow_succ',Nat.sub_add_cancel (pos x)]
  rfl

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
  (o : Order V) (i v : V) (a : ℝ≥0∞)

def skipTransform :=
  ∑' r : G.network.SkipWords o v, G.network.probability r.val *
    response (G.network.D i) a (number r.val i)

def roundTransform :=
  ∑' r : G.network.FirstRound o v, G.network.probability r.val *
    response (G.network.D i) a (number r.val i)

theorem skip_limit (ne : i ≠ v) (fa : a ≠ ⊤) :
    Tendsto (fun k : ℕ => (1+(k : ℝ≥0∞))*G.pairTransform i v a k o)
      atTop (𝓝 (G.skipTransform o i v a)) := by
  let w (r : G.network.Histories o) := G.network.probability r.val *
    response (G.network.D i) a (number r.val i)
  have tot : (∑' r, w r) ≠ ⊤ := by
    have h : (1+a)*(∑' r, w r) = 1 := by
      simpa only [pairTransform,response_zero,add_zero,mul_one,mul_zero,zero_mul,w] using
        G.pair_transform i v a 0 o ne fa (by simp)
    rw [mul_comm] at h
    rw [ENNReal.eq_inv_of_mul_eq_one_left h]
    simp
  have pos (r : G.network.Histories o) : 1 ≤ number r.val v := by
    rw [G.undirected.counts o r]; exact Nat.succ_pos _
  have law := G.undirected.skip_law o v (fun n => response (G.network.D i) a (n i))
  simp only [ne,↓reduceIte] at law
  unfold skipTransform
  rw [law]
  simpa only [w,mul_assoc,pairTransform] using single_limit w _ tot pos
    (G.network.nonzero v) (G.network.bounded v)

theorem skip_transform (ne : i ≠ v) (fa : a ≠ ⊤) :
    (1+a)*G.skipTransform o i v a =
      1 + a*G.connection i v*G.skipTransform o i v a := by
  have h := G.skip_limit o i v a ne fa
  have h' := ENNReal.Tendsto.mul (fraction_large one_ne_zero ENNReal.one_ne_top)
    (.inl one_ne_zero) h (.inr ENNReal.one_ne_top)
  have cancel (k : ℕ) : (k : ℝ≥0∞)/(1+k)*((1+k)*G.pairTransform i v a k o) =
      (k : ℝ≥0∞)*G.pairTransform i v a k o := by
    rw [← mul_assoc,ENNReal.div_mul_cancel (by simp) (by simp)]
  simp only [cancel,one_mul] at h'
  have lhs := ENNReal.Tendsto.const_mul (a := 1+a) h (.inr (by simp [fa]))
  have rhs := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add
    (ENNReal.Tendsto.const_mul (a := a*G.connection i v) h'
      (.inr (ENNReal.mul_ne_top fa (G.connection_finite i v))))
  refine tendsto_nhds_unique (lhs.congr' ?_) rhs
  apply Eventually.of_forall
  intro k
  dsimp only
  rw [← mul_assoc,G.pair_transform i v a k o ne fa (by simp)]
  ac_rfl

theorem round_transform (ne : i ≠ v) (fa : a ≠ ⊤) :
    G.roundTransform o i v a + a/(1+a)*G.connection i v = 1 := by
  have scale := G.pair_transform i v a 0 (o.first v) ne fa (by simp)
  simp only [add_zero,mul_one,mul_zero,zero_mul,pairTransform,response_zero] at scale
  let f (w : Tape V E) := response (G.network.D i) a (number w i)
  have dec := G.network.round_product o v f f f (by
    intro x y; simp [f,response,number,pow_add])
  have full : (1+a)*(G.roundTransform o i v a * G.skipTransform o i v a) = 1 := by
    unfold roundTransform skipTransform
    rw [← dec]
    exact scale
  have eq := G.skip_transform o i v a ne fa
  have scaled : G.roundTransform o i v a * G.skipTransform o i v a = (1+a)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans full)
  calc
    _ = G.roundTransform o i v a +
        a * G.connection i v * (G.roundTransform o i v a * G.skipTransform o i v a) := by
          rw [scaled,div_eq_mul_inv]; ac_rfl
    _ = G.roundTransform o i v a *
        (1 + a * G.connection i v * G.skipTransform o i v a) := by
          rw [mul_add,mul_one]; ac_rfl
    _ = 1 := by rw [← eq,mul_left_comm,full]

set_option pp.fullNames true
#print axioms Forest.Multigraph.skip_transform
#print axioms Forest.Multigraph.round_transform
end
end Forest.Multigraph
