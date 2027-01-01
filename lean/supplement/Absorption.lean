import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.List

/-! A finite alphabet, a deterministic state transition and probabilities
attached to letters. A word is accepted exactly at the first terminal visit.
A positive-probability descent from every live state suffices for total
absorption. The proof does not assume finite expected duration. -/
namespace Forest
noncomputable section
open Classical
open scoped ENNReal
variable {S J : Type}

structure Machine (S J : Type) where
  done : S → Prop
  legal : S → J → Prop
  step : S → J → S
  weight : J → ℝ≥0∞

namespace Machine
variable (M : Machine S J)

def Accept : S → List J → Prop
  | s, [] => M.done s
  | s, j::w => ¬ M.done s ∧ M.legal s j ∧ Accept (M.step s j) w

def pay (s : S) (w : List J) :=
  if M.Accept s w then (w.map M.weight).prod else 0

def prob (s : S) (j : J) := if M.legal s j then M.weight j else 0

def total (s : S) := ∑' w, M.pay s w

def partialMass (s : S) (n : Nat) :=
  ∑' w : List J, if w.length ≤ n then M.pay s w else 0

theorem pay_cons {s : S} (h : ¬ M.done s) (j : J) (w : List J) :
    M.pay s (j::w) = M.prob s j * M.pay (M.step s j) w := by
  by_cases a : M.legal s j <;> by_cases b : M.Accept (M.step s j) w <;>
    simp [pay,Accept,prob,h,a,b]

theorem total_done {s : S} (h : M.done s) : M.total s = 1 := by
  unfold total
  rw [tsum_eq_single []]
  · simp [pay,Accept,h]
  · intro w nw
    cases w with
    | nil => contradiction
    | cons => simp [pay,Accept,h]

variable [Fintype J]

theorem split_words (g : List J → ℝ≥0∞) (h : g [] = 0) :
    ∑' w, g w = ∑ j, ∑' w, g (j::w) := by
  let e : (J × List J) ≃ {w : List J // w ≠ []} := {
    toFun := fun z => ⟨z.1::z.2,by simp⟩
    invFun := fun
      | ⟨[],ne⟩ => (ne rfl).elim
      | ⟨a::w,_⟩ => (a,w)
    left_inv := by rintro ⟨a,w⟩; rfl
    right_inv := by rintro ⟨_|⟨a,w⟩,ne⟩; contradiction; rfl }
  have sub : Function.support g ⊆ {w | w ≠ []} := by
    intro w hw
    change g w ≠ 0 at hw
    exact fun he => hw (he.symm ▸ h)
  refine (tsum_subtype_eq_of_support_subset sub).symm.trans ?_
  refine (e.tsum_eq (fun z => g z.val)).symm.trans ?_
  rw [tsum_prod',tsum_fintype]
  rfl

theorem bellman {s : S} (h : ¬M.done s) :
    M.total s = ∑ j, M.prob s j * M.total (M.step s j) := by
  unfold total
  rw [split_words _ (by simp [pay,Accept,h])]
  simp only [M.pay_cons h,ENNReal.tsum_mul_left]

theorem partial_step {s : S} (h : ¬M.done s) (n : Nat) :
    M.partialMass s (n+1) = ∑ j, M.prob s j * M.partialMass (M.step s j) n := by
  unfold partialMass
  rw [split_words _ (by simp [pay,Accept,h])]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  by_cases a : w.length ≤ n <;> simp [M.pay_cons h,a]

def Stochastic := ∀ s, ¬M.done s → ∑ j, M.prob s j = 1

theorem partial_le (row : M.Stochastic) (s : S) (n : Nat) :
    M.partialMass s n ≤ 1 := by
  induction n generalizing s with
  | zero =>
    unfold partialMass
    rw [tsum_eq_single []]
    · by_cases h : M.done s <;> simp [pay,Accept,h]
    · intro w hw
      cases w <;> simp_all
  | succ n ih =>
    by_cases h : M.done s
    · rw [← M.total_done h]
      apply tsum_le_tsum
      intro w; dsimp only; split <;> simp
    · rw [M.partial_step h,← row s h]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_of_le_one_right (by simp) (ih _)

theorem total_le (row : M.Stochastic) (s : S) : M.total s ≤ 1 := by
  rw [total,tsum_eq_iSup_sum]
  apply iSup_le
  intro words
  let n := words.sup List.length
  apply le_trans _ (M.partial_le row s n)
  rw [partialMass,tsum_eq_iSup_sum]
  apply le_iSup_of_le words
  apply Finset.sum_le_sum
  intro w hw
  have a : w.length ≤ n := Finset.le_sup hw
  simp [a]

def Escape (rank : S → Nat) :=
  ∀ s, ¬M.done s → ∃ j, M.prob s j ≠ 0 ∧ rank (M.step s j) < rank s

theorem beat_min (row : M.Stochastic) (m : ℝ≥0∞) (lower : ∀ u, m ≤ M.total u)
    {s : S} (h : ¬M.done s) {a : J} (pos : M.prob s a ≠ 0)
    (better : m < M.total (M.step s a)) : m < M.total s := by
  let f := fun j => M.prob s j * m
  let g := fun j => M.prob s j * M.total (M.step s j)
  have eq : ∑ j, f j = m := by rw [← Finset.sum_mul,row s h,one_mul]
  have fin (j : J) : M.prob s j ≠ ⊤ :=
    ENNReal.sum_ne_top.mp (by rw [row s h]; simp : (∑ i, M.prob s i) ≠ ⊤)
      j (Finset.mem_univ _)
  have fg : f a < g a := ENNReal.mul_lt_mul_right pos (fin a) better
  have sm : ∑ j ∈ Finset.univ.erase a, f j ≤ ∑ j ∈ Finset.univ.erase a, g j :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_right (lower _) (M.prob s j))
  have small : (∑ j ∈ Finset.univ.erase a, f j) ≠ ⊤ := by
    have mf : m ≤ 1 := (lower s).trans (M.total_le row s)
    exact ENNReal.sum_ne_top.mpr (fun j _ =>
      ENNReal.mul_ne_top (fin j) ((lt_of_le_of_lt mf ENNReal.one_lt_top).ne))
  rw [M.bellman h]
  change m < ∑ j, g j
  rw [← eq,← Finset.add_sum_erase _ f (Finset.mem_univ a),
    ← Finset.add_sum_erase _ g (Finset.mem_univ a)]
  exact lt_of_lt_of_le ((ENNReal.add_lt_add_iff_right small).mpr fg) (add_le_add_right sm _)

/-- The sum of probabilities of finite first-termination histories is one.
There is no additional hypothesis on their number or duration. -/
theorem absorption [Finite S] (row : M.Stochastic) {rank : S → Nat}
    (escape : M.Escape rank) (s : S) : M.total s = 1 := by
  let _ := Fintype.ofFinite S
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ M.total ⟨s,Finset.mem_univ _⟩
  have lower (u : S) := hz u (Finset.mem_univ _)
  apply le_antisymm (M.total_le row s)
  by_contra! bad
  have low : M.total z < 1 := lt_of_le_of_lt (lower s) bad
  have better (u : S) : M.total z < M.total u := by
    induction nr : rank u using Nat.strongRecOn generalizing u with
    | ind n ih =>
      by_cases h : M.done u
      · rwa [M.total_done h]
      · obtain ⟨j,p,lt⟩ := escape u h
        exact M.beat_min row _ lower h p (ih _ (lt.trans_eq nr) _ rfl)
  exact (lt_irrefl _ (better z)).elim

/-- A purely combinatorial change of sample space. -/
theorem reindex [Finite S] (row : M.Stochastic) {rank : S → Nat}
    (escape : M.Escape rank) (s : S) {R : Type} (raw : R → List J)
    (inj : Function.Injective raw)
    (complete : ∀ w, M.Accept s w ↔ ∃ r, raw r = w) :
    (∑' r, ((raw r).map M.weight).prod) = 1 := by
  rw [← M.absorption row escape s]
  let e := Equiv.ofInjective raw inj
  change (∑' r, ((e r).val.map M.weight).prod) = _
  rw [e.tsum_eq (fun z => (z.val.map M.weight).prod)]
  refine (tsum_subtype (Set.range raw) (fun w => (w.map M.weight).prod)).trans ?_
  apply tsum_congr
  intro w
  by_cases h : M.Accept s w
  · exact (Set.indicator_of_mem ((complete w).mp h : w ∈ Set.range raw) _).trans
      (by simp [pay,h])
  · have a : w ∉ Set.range raw := fun e => h ((complete w).mpr e)
    simp [Set.indicator,a,pay,h]

end Machine
end
end Forest
