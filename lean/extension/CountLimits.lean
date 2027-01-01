import TwoPins

/-! Nonnegative difference quotients of the count transform. The limit
argument uses only monotone convergence over the discrete history space. -/
namespace Forest.Multigraph.Pin
noncomputable section
open Classical Filter
open scoped ENNReal Topology

theorem monotone_tsum_limit {α : Type} (f : α → ℕ → ℝ≥0∞) (g : α → ℝ≥0∞)
    (mono : ∀ x, Monotone (f x)) (lim : ∀ x, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∑' x, f x n) atTop (𝓝 (∑' x, g x)) := by
  have h : Monotone (fun n => ∑' x, f x n) :=
    fun _ _ e => tsum_le_tsum (fun x => mono x e)
  have top : (⨆ n, ∑' x, f x n) = ∑' x, g x := by
    apply le_antisymm
    · exact iSup_le (fun n => tsum_le_tsum (fun x => (mono x).ge_of_tendsto (lim x) n))
    · rw [tsum_eq_iSup_sum]
      apply iSup_le
      intro s
      apply le_of_tendsto (tendsto_finsetSum (f := f) s (fun x _ => lim x))
      apply Eventually.of_forall
      intro n
      apply le_iSup_of_le n
      rw [tsum_eq_iSup_sum]
      exact le_iSup (fun t : Finset α => ∑ x ∈ t, f x n) s
  rw [← top]
  exact tendsto_atTop_iSup h

def stepSize (k : ℕ) : ℝ≥0∞ := ((k+1 : ℕ) : ℝ≥0∞)⁻¹

theorem step_size_limit : Tendsto stepSize atTop (𝓝 0) :=
  ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)

theorem step_size_anti : Antitone stepSize := by
  intro i j h
  exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.succ_le_succ h))

theorem step_size_pos (k : ℕ) : stepSize k ≠ 0 := by simp [stepSize]
theorem step_size_finite (k : ℕ) : stepSize k ≠ ⊤ := by simp [stepSize]

/-- The quotient (1 - response)/a, written as a finite sum even at a = 0. -/
def slope (D a : ℝ≥0∞) (n : ℕ) :=
  (∑ k ∈ Finset.range n, response D a k) * (D+a)⁻¹

variable {D a : ℝ≥0∞}

theorem split_response (nz : D ≠ 0) (ft : D ≠ ⊤) (ha : a ≠ ⊤) (n : ℕ) :
    response D a n + a * slope D a n = 1 := by
  have h : D / (D+a) + a * (D+a)⁻¹ = 1 := by
    rw [div_eq_mul_inv,← add_mul,ENNReal.mul_inv_cancel (by simp [nz])
      (ENNReal.add_ne_top.mpr ⟨ft,ha⟩)]
  induction n with
  | zero => simp [response,slope]
  | succ n ih =>
    have next : response D a (n+1) = response D a n * (D / (D+a)) := pow_succ _ _
    rw [next,slope,Finset.sum_range_succ]
    calc
      _ = response D a n * (D / (D+a) + a * (D+a)⁻¹) + a * slope D a n := by
        unfold slope; ring
      _ = 1 := by rw [h,mul_one,ih]

theorem response_mono (D : ℝ≥0∞) (n : ℕ) :
    Monotone (fun k => response D (stepSize k) n) := by
  intro i j h
  dsimp only [response]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact pow_le_pow_left₀ (by simp) (mul_le_mul_right
    (ENNReal.inv_le_inv.mpr (add_le_add_right (step_size_anti h) D)) D) n

theorem response_limit (nz : D ≠ 0) (ft : D ≠ ⊤) (n : ℕ) :
    Tendsto (fun k => response D (stepSize k) n) atTop (𝓝 1) := by
  have plus : Tendsto (fun k => D + stepSize k) atTop (𝓝 D) := by
    simpa using (tendsto_const_nhds (x := D)).add step_size_limit
  have div := ENNReal.Tendsto.const_div (a := D) plus (.inl ft)
  simpa only [response,ENNReal.div_self nz ft,one_pow] using ENNReal.Tendsto.pow (n := n) div

theorem slope_mono (D : ℝ≥0∞) (n : ℕ) :
    Monotone (fun k => slope D (stepSize k) n) := by
  intro i j h
  apply mul_le_mul' (Finset.sum_le_sum (fun k _ => response_mono D k h))
  exact ENNReal.inv_le_inv.mpr (add_le_add_right (step_size_anti h) D)

theorem slope_limit (nz : D ≠ 0) (ft : D ≠ ⊤) (n : ℕ) :
    Tendsto (fun k => slope D (stepSize k) n) atTop (𝓝 ((n : ℝ≥0∞) / D)) := by
  have plus : Tendsto (fun k => D + stepSize k) atTop (𝓝 D) := by
    simpa using (tendsto_const_nhds (x := D)).add step_size_limit
  have total : Tendsto (fun k => ∑ r ∈ Finset.range n, response D (stepSize k) r)
      atTop (𝓝 (n : ℝ≥0∞)) := by
    simpa using tendsto_finsetSum (f := fun r k => response D (stepSize k) r)
      (a := fun _ => 1) (Finset.range n) (fun r _ => response_limit nz ft r)
  exact ENNReal.Tendsto.div total (.inr nz) plus (.inl ft)

end
end Forest.Multigraph.Pin
