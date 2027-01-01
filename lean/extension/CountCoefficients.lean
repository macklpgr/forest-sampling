import OneDraw

/-! Uniqueness of a count distribution from its values at D/(D+k).
Remove lower coefficients and take the limit k → ∞ after each removal. -/
namespace Forest.Multigraph.Pin
noncomputable section
open Classical Filter
open scoped ENNReal Topology
variable {α β : Type} (w : α → ℝ≥0∞) (n : α → ℕ) (D : ℝ≥0∞) (m : ℕ)

def above (x : α) := if m ≤ n x then w x else 0

def coefficient := ∑' x, if n x = m then w x else 0

def seriesTail (k : ℕ) := ∑' x, above w n m x * response D k (n x - m)

theorem above_finite (ft : (∑' x, w x) ≠ ⊤) :
    (∑' x, above w n m x) ≠ ⊤ := by
  apply ne_top_of_le_ne_top ft
  apply tsum_le_tsum
  intro x
  unfold above
  split <;> simp

theorem tail_limit (ft : (∑' x, w x) ≠ ⊤) (nz : D ≠ 0) (fd : D ≠ ⊤) :
    Tendsto (seriesTail w n D m) atTop (𝓝 (coefficient w n m)) := by
  have h := one_draw_limit (above w n m) (fun x => n x - m + 1)
    (above_finite w n m ft) nz fd
  have eq (x : α) :
      (if n x - m + 1 ≤ 1 then above w n m x else 0) =
      if n x = m then w x else 0 := by
    by_cases e : n x = m
    · simp [above,e]
    by_cases l : m ≤ n x
    · rw [ite_eq_right (show ¬n x - m + 1 ≤ 1 by omega),ite_eq_right e]
    · simp [above,l,e]
  simp only [eq,Nat.add_sub_cancel] at h
  exact h

theorem split_tail (k : ℕ) :
    seriesTail w n D m k = coefficient w n m + (D/(D+k))*seriesTail w n D (m+1) k := by
  unfold seriesTail coefficient
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_congr
  intro x
  by_cases eq : n x = m
  · simp [above,eq,response]
  by_cases lt : n x < m
  · simp [above,eq,not_le.mpr lt,show ¬m+1 ≤ n x by omega]
  have gt : m+1 ≤ n x := by omega
  have e : n x - m = n x - (m+1) + 1 := by omega
  simp only [above,eq,gt,not_lt.mp lt,↓reduceIte,response,e,pow_succ',zero_add]
  exact mul_left_comm ..

theorem coefficients (u : β → ℝ≥0∞) (r : β → ℕ)
    (fw : (∑' x, w x) ≠ ⊤) (fu : (∑' x, u x) ≠ ⊤)
    (nz : D ≠ 0) (fd : D ≠ ⊤)
    (same : ∀ k : ℕ, (∑' x, w x * response D k (n x)) =
      ∑' x, u x * response D k (r x)) :
    coefficient w n m = coefficient u r m := by
  have tails (l : ℕ) : seriesTail w n D l = seriesTail u r D l := by
    induction l with
    | zero =>
      funext k
      simpa [seriesTail,above] using same k
    | succ l ih =>
      have h := tail_limit w n D l fw nz fd
      rw [ih] at h
      have eq := tendsto_nhds_unique h (tail_limit u r D l fu nz fd)
      have ft : coefficient u r l ≠ ⊤ := by
        apply ne_top_of_le_ne_top fu
        apply tsum_le_tsum
        intro x; dsimp only; split <;> simp
      funext k
      have e := congrFun ih k
      rw [split_tail,split_tail u,eq] at e
      have nk : D/(D+k) ≠ 0 := by simp [div_eq_mul_inv,nz,fd]
      have fk : D/(D+k) ≠ ⊤ := by
        rw [div_eq_mul_inv]
        exact ENNReal.mul_ne_top fd (ENNReal.inv_ne_top.mpr (by simp [nz]))
      exact (ENNReal.mul_right_inj nk fk).mp ((ENNReal.add_right_inj ft).mp e)
  have h := tail_limit w n D m fw nz fd
  rw [tails] at h
  exact tendsto_nhds_unique h (tail_limit u r D m fu nz fd)

end
end Forest.Multigraph.Pin
