import RawWeights

/-! An actual instruction is either an edge label or a pop. In the
flagged case it is the *last* action on a two-cycle that becomes a pop. -/
namespace Forest.Pieces.Turns
noncomputable section
open Classical
open scoped ENNReal
variable {V C E B : Type} {P : Pieces V C} {A : P.Turns}

structure Letters (A : P.Turns) (E : Type) where
  arrow : C → V → E
  flagged : C → Option E
  flip : ∀ c e, flagged c = some e → ∀ y, P.hits c y →
    A.next c y ≠ y ∧ A.next c (A.next c y) = y

namespace Letters
variable (L : A.Letters E)

def cycle (c : C) (y : V) (t : List V) : List (V × Option E) :=
  match L.flagged c,t with
  | some e,[z] => [(y,some e),(z,none)]
  | _,_ => (y::t).map (fun v => (v,some (L.arrow c v)))

def spelling (final : V → Option E) : Spelling V C (Option E) where
  final := final
  cycle := L.cycle
  tails c y t := by
    unfold cycle
    split <;> simp [Function.comp_def]

theorem dimer {c : C} {y : V} {t : List V} {e : E}
    (flag : L.flagged c = some e) (hit : P.hits c y)
    (nd : (y::t).Nodup) (loop : Steps (A.next c) y (y::t) y) :
    t = [A.next c y] ∧ L.cycle c y t = [(y,some e),(A.next c y,none)] := by
  obtain ⟨ne,flip⟩ := L.flip c e flag y hit
  have h : Steps (A.next c) y [y,A.next c y] y := by
    apply Steps.cons
    apply Steps.cons
    rw [flip]
    exact .nil _
  have eq := (loop.unique h (by simp) (by simp) nd (by simp [Ne.symm ne])).1
  have et := (List.cons.inj eq).2
  exact ⟨et,by simp [cycle,flag,et]⟩

def draw (w : E → ℝ≥0∞) (D : V → ℝ≥0∞) (v : V) (a : Option E) :=
  (a.elim 1 w) * (D v)⁻¹

variable [Fintype V]

def q (w : E → ℝ≥0∞) (D : V → ℝ≥0∞) (c : C) :=
  match L.flagged c with
  | some e => w e * ∏ v, if P.hits c v then (D v)⁻¹ else 1
  | none => ∏ v, if P.hits c v then w (L.arrow c v) * (D v)⁻¹ else 1

theorem correct (final : V → Option E) (w : E → ℝ≥0∞) (D : V → ℝ≥0∞) :
    A.CorrectCycles (L.spelling final) (draw w D) (L.q w D) := by
  intro c y t nd loop supp
  change price (draw w D) (L.cycle c y t) = _
  have prod (f : V → ℝ≥0∞) :
      (∏ v, if P.hits c v then f v else 1) = ((y::t).map f).prod := by
    rw [support_product _ _ nd]
    apply Finset.prod_congr rfl
    intro v _
    by_cases h : P.hits c v <;> simp [supp v,h]
  cases eq : L.flagged c with
  | none =>
    unfold q
    rw [eq]
    change _ = ∏ v, if P.hits c v then w (L.arrow c v) * (D v)⁻¹ else 1
    rw [prod (fun v => w (L.arrow c v) * (D v)⁻¹)]
    simp [cycle,eq,price,draw,Function.comp_def]
  | some e =>
    obtain ⟨et,word⟩ := L.dimer eq ((supp y).mp (by simp)) nd loop
    unfold q
    rw [eq,word]
    change _ = w e * ∏ v, if P.hits c v then (D v)⁻¹ else 1
    rw [prod (fun v => (D v)⁻¹),et]
    simp [price,draw,mul_assoc]

def treeWeight (final : V → Option E) (w : E → ℝ≥0∞) := ∏ v, (final v).elim 1 w

theorem forest_full (final : V → Option E) (w : E → ℝ≥0∞) (D : V → ℝ≥0∞) :
    forestPrice (L.spelling final) (fun _ => False) (draw w D) =
    (∏ v, (D v)⁻¹) * treeWeight final w := by
  simp [forestPrice,spelling,draw,treeWeight,Finset.prod_mul_distrib,mul_comm]

theorem forest_skip (final : V → Option E) (w : E → ℝ≥0∞) (D : V → ℝ≥0∞)
    (r : V) (stop : final r = none) (nz : D r ≠ 0) (ft : D r ≠ ⊤) :
    forestPrice (L.spelling final) (fun v => v = r) (draw w D) =
    D r * ((∏ v, (D v)⁻¹) * treeWeight final w) := by
  rw [← L.forest_full final w D]
  have h (v : V) : (if v = r then 1 else draw w D v (final v)) =
      (if v = r then D r else 1) * draw w D v (final v) := by
    by_cases hv : v = r
    · subst v; simp [draw,stop,ENNReal.mul_inv_cancel nz ft]
    · simp [hv]
  simp only [forestPrice,spelling,h,Finset.prod_mul_distrib]
  simp

end Letters
end
end Forest.Pieces.Turns
