import CountLimits

/-! As a pin grows, the contribution of histories with more than one
draw at that vertex vanishes after removing one power of the transform. -/
namespace Forest.Multigraph.Pin
noncomputable section
open Classical Filter
open scoped ENNReal Topology

variable {D : ℝ≥0∞}

theorem fraction_eq (nz : D ≠ 0) (ft : D ≠ ⊤) (k : ℕ) :
    (k : ℝ≥0∞) / (D+k) = 1 - D/(D+k) := by
  apply ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
  rw [← ENNReal.add_div,add_comm (k : ℝ≥0∞),
    ENNReal.div_self (by simp [nz]) (by simp [ft])]

theorem fraction_small (ft : D ≠ ⊤) :
    Tendsto (fun k : ℕ => D/(D+k)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_div (a := D)
    ((tendsto_const_nhds (x := D)).add ENNReal.tendsto_nat_nhds_top) (.inr ft)
  simpa using h

theorem fraction_large (nz : D ≠ 0) (ft : D ≠ ⊤) :
    Tendsto (fun k : ℕ => (k : ℝ≥0∞)/(D+k)) atTop (𝓝 1) := by
  simp only [fraction_eq nz ft]
  simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    (fraction_small ft) (by simp)

theorem rate_limit (nz : D ≠ 0) (ft : D ≠ ⊤) :
    Tendsto (fun k : ℕ => (1+(k : ℝ≥0∞))*(D/(D+k))) atTop (𝓝 D) := by
  have eq (k : ℕ) : (1+(k : ℝ≥0∞))*(D/(D+k)) = D/(D+k) + D*((k : ℝ≥0∞)/(D+k)) := by
    rw [add_mul,one_mul,div_eq_mul_inv,div_eq_mul_inv,mul_left_comm (k : ℝ≥0∞)]
  simp only [eq]
  simpa using (fraction_small ft).add
    (ENNReal.Tendsto.const_mul (a := D) (fraction_large nz ft) (.inr ft))

theorem one_draw_limit {α : Type} (w : α → ℝ≥0∞) (n : α → ℕ)
    (total : (∑' x, w x) ≠ ⊤) (nz : D ≠ 0) (ft : D ≠ ⊤) :
    Tendsto (fun k : ℕ => ∑' x, w x * response D k (n x - 1)) atTop
      (𝓝 (∑' x, if n x ≤ 1 then w x else 0)) := by
  let base (x : α) := if n x ≤ 1 then w x else 0
  have high : Tendsto (fun k : ℕ => (∑' x, base x) + (∑' x, w x)*(D/(D+k))) atTop (𝓝 (∑' x, base x)) := by
    simpa using (tendsto_const_nhds (x := ∑' x, base x)).add
      (ENNReal.Tendsto.const_mul (a := ∑' x, w x) (fraction_small ft) (.inr total))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
  · intro k
    apply tsum_le_tsum
    intro x
    dsimp only
    by_cases h : n x ≤ 1
    · simp [base,h,response,Nat.sub_eq_zero_of_le h]
    · simp [base,h]
  · intro k
    change _ ≤ (∑' x, base x) + (∑' x, w x)*(D/(D+k))
    rw [← ENNReal.tsum_mul_right,← tsum_add]
    apply tsum_le_tsum
    intro x
    dsimp only
    by_cases h : n x ≤ 1
    · simp [base,h,response,Nat.sub_eq_zero_of_le h]
    · have le : D/(D+k) ≤ 1 := by
        rw [← ENNReal.div_self (show D+k ≠ 0 by simp [nz]) (by simp [ft])]
        rw [div_eq_mul_inv,div_eq_mul_inv]
        exact mul_le_mul_left le_self_add _
      have pos : 1 ≤ n x - 1 := by omega
      have bound : response D k (n x - 1) ≤ D/(D+k) := by
        simpa only [response,pow_one] using pow_le_pow_of_le_one (by simp) le pos
      simp only [base,h,↓reduceIte,zero_add]
      exact mul_le_mul_right bound _

theorem extract_one {α : Type} (w : α → ℝ≥0∞) (n : α → ℕ) (c : ℝ≥0∞)
    (total : ∑' x, w x = 1) (pos : ∀ x, 1 ≤ n x)
    (nz : D ≠ 0) (ft : D ≠ ⊤)
    (identity : ∀ k : ℕ, (1+(k : ℝ≥0∞))*(∑' x, w x * response D k (n x)) +
      (k : ℝ≥0∞)/(1+k)*c = 1) :
    D * (∑' x, if n x = 1 then w x else 0) + c = 1 := by
  have lim := (ENNReal.Tendsto.mul (rate_limit nz ft) (.inl nz)
    (one_draw_limit w n (by rw [total]; simp) nz ft) (.inr ft)).add
      (ENNReal.Tendsto.mul_const (b := c) (fraction_large one_ne_zero ENNReal.one_ne_top)
        (.inl one_ne_zero))
  have eq (k : ℕ) :
      (1+(k : ℝ≥0∞))*(D/(D+k))*(∑' x, w x * response D k (n x - 1)) +
      (k : ℝ≥0∞)/(1+k)*c = 1 := by
    refine Eq.trans ?_ (identity k)
    rw [mul_assoc,← ENNReal.tsum_mul_left]
    congr 2
    apply tsum_congr
    intro x
    rw [mul_left_comm,response,← pow_succ',Nat.sub_add_cancel (pos x)]
    rfl
  have iff (x) : n x ≤ 1 ↔ n x = 1 := ⟨fun h => le_antisymm h (pos x),le_of_eq⟩
  simp only [eq,one_mul,iff] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

end
end Forest.Multigraph.Pin
