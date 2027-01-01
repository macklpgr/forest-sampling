import GraphSampling

/-! Expectations on raw words and the sum of the vertex normalizers. -/
namespace Forest.Network
noncomputable section
open Classical
open scoped ENNReal
variable {V E : Type} [Fintype V] [Fintype E] {N : Network V E}

omit [Fintype E] in
theorem sum_counts (w : Tape V E) :
    (∑ x : V, (number w x : ℝ≥0∞)) = (w.length : ℝ≥0∞) := by
  induction w with
  | nil => simp [number]
  | cons j w ih =>
    have inc (x : V) : (number (j::w) x : ℝ≥0∞) =
        (number w x : ℝ≥0∞) + if j.1 = x then 1 else 0 := by
      by_cases eq : j.1 = x <;> simp [number,eq]
    simp only [inc,Finset.sum_add_distrib,ih]
    simp

namespace Undirected
variable (U : N.Undirected) (o : Order V)
include U

theorem expectation (x : V) :
    (∑' r : N.Histories o, (number r.val x : ℝ≥0∞) * N.probability r.val) = N.D x := by
  have h := U.mean o x
  simp only [← ENNReal.tsum_mul_left] at h
  rw [tsum_comm] at h
  refine (tsum_congr ?_).trans h
  intro r
  let k := ((U.pairs o r).2.queue x).length
  have eq : number r.val x = k + 1 := U.counts o r x
  rw [tsum_eq_single k]
  · simp [eq]
  · intro j ne
    simp [eq,Ne.symm ne]

theorem expected_total :
    (∑' r : N.Histories o, (r.val.length : ℝ≥0∞) * N.probability r.val) = ∑ x, N.D x := by
  have eq (r : N.Histories o) : (r.val.length : ℝ≥0∞) * N.probability r.val =
      ∑' x : V, (number r.val x : ℝ≥0∞) * N.probability r.val := by
    rw [tsum_fintype,← Finset.sum_mul,sum_counts]
  simp only [eq]
  rw [tsum_comm,tsum_fintype]
  simp only [U.expectation o]

omit [Fintype E] in
theorem incidence_sum (e : E) :
    (∑ x, if N.other x e ≠ none then N.weight e else 0) = 2 * N.weight e := by
  obtain ⟨a,b,ab⟩ := U.exists_pair e
  have ba := U.reverse _ _ _ ab
  have ne : a ≠ b := fun h => N.loopless _ _ (ab.trans (congrArg some h.symm))
  have split (x : V) : (if N.other x e ≠ none then N.weight e else 0) =
      (if x = a then N.weight e else 0) + (if x = b then N.weight e else 0) := by
    by_cases xa : x = a
    · subst x; simp [ab,ne]
    by_cases xb : x = b
    · subst x; simp [ba,Ne.symm ne]
    have missing : N.other x e = none := by
      cases eq : N.other x e with
      | none => rfl
      | some z =>
        rcases U.unique _ _ _ eq _ _ ab with ⟨p,_⟩|⟨p,_⟩
        · exact (xa p).elim
        · exact (xb p).elim
    simp [missing,xa,xb]
  simp only [split,Finset.sum_add_distrib]
  simp [two_mul]

theorem normalizers :
    (∑ x, N.D x) = (Fintype.card V : ℝ≥0∞) + 2 * ∑ e, N.weight e := by
  unfold D
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  simp only [U.incidence_sum,← Finset.mul_sum]
  simp

theorem cost :
    (∑' r : N.Histories o, (r.val.length : ℝ≥0∞) * N.probability r.val) =
      (Fintype.card V : ℝ≥0∞) + 2 * ∑ e, N.weight e :=
  (U.expected_total o).trans U.normalizers

theorem unit_cost (unit : ∀ e, N.weight e = 1) :
    (∑' r : N.Histories o, (r.val.length : ℝ≥0∞) * N.probability r.val) =
      (Fintype.card V : ℝ≥0∞) + 2 * (Fintype.card E : ℝ≥0∞) := by
  rw [U.cost]
  simp [unit]

end Undirected
end
end Forest.Network
