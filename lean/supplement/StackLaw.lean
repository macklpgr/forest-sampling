import Letters

/-! Theorems for the actual edge/pop alphabet, using the local stack
certificates as the sample space. -/
namespace Forest.Pieces.Turns
noncomputable section
open Classical
open scoped ENNReal
variable {V C E B : Type} {P : Pieces V C} {A : P.Turns}
  {ss tt : List V} {G G' : B → ForestMap V} {r : V} [Fintype V]

namespace Letters
variable (L : A.Letters E) (w : E → ℝ≥0∞) (D : V → ℝ≥0∞)
  (parent : B → V → Option E)

abbrev spells (L : A.Letters E) (parent : B → V → Option E) (b : B) :=
  L.spelling (parent b)

abbrev Walk (L : A.Letters E) (G : B → ForestMap V) (parent : B → V → Option E)
    (ss : List V) := A.StackRun G (L.spells parent) ss (fun _ => False)

abbrev Skip (L : A.Letters E) (G : B → ForestMap V) (parent : B → V → Option E)
    (ss : List V) (r : V) := A.StackRun G (L.spells parent) ss (fun v => v = r)

def base (w : E → ℝ≥0∞) (D : V → ℝ≥0∞) (parent : B → V → Option E) (b : B) :=
  (∏ v, (D v)⁻¹) * treeWeight (parent b) w

theorem factor (a : L.Walk G parent ss) :
    price (draw w D) a.raw = a.tag.weight (base w D parent) (L.q w D) :=
  StackRun.price_eq _ _ _ (fun b => L.correct (parent b) w D)
    (fun b => L.forest_full (parent b) w D) a

theorem factor_skip (a : L.Skip G parent ss r) (stop : ∀ b, parent b r = none)
    (nz : D r ≠ 0) (ft : D r ≠ ⊤) :
    price (draw w D) a.raw =
      a.tag.weight (fun b => D r * base w D parent b) (L.q w D) :=
  StackRun.price_eq _ _ _ (fun b => L.correct (parent b) w D)
    (fun b => L.forest_skip (parent b) w D r (stop b) nz ft) a

variable (all : ∀ v, v ∈ ss)
    (total : (∑' a : L.Walk G parent ss, price (draw w D) a.raw) = 1)
include all total

theorem norm :
    (∑' a : A.Full G ss, a.weight (base w D parent) (L.q w D)) = 1 := by
  rw [← (tagEquiv A G (L.spells parent) ss _ all (fun _ _ h => h)).tsum_eq]
  exact (tsum_congr (fun a => (L.factor w D parent a).symm)).trans total

theorem forest_law (b : B) :
    (∑' a : L.Walk G parent ss, if a.output = b then price (draw w D) a.raw else 0) =
      treeWeight (parent b) w / ∑' i, treeWeight (parent i) w := by
  have n := L.norm w D parent all total
  have h := normalized _ _ all n
  have e := output _ _ all n b
  rw [← (tagEquiv A G (L.spells parent) ss _ all (fun _ _ h => h)).tsum_eq] at e
  have s : (∑' i, base w D parent i) =
      (∏ v, (D v)⁻¹) * ∑' i, treeWeight (parent i) w := ENNReal.tsum_mul_left
  rw [product_mass,s,mul_comm (∏ v, (D v)⁻¹),mul_assoc] at h
  have t := ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans h)
  calc
    _ = base w D parent b / ∑' i, base w D parent i := by
      refine (tsum_congr ?_).trans e
      intro a; rw [L.factor w D parent a]; rfl
    _ = _ := by
      have np := normalized _ _ all n
      rw [product_mass,mul_comm] at np
      rw [div_eq_mul_inv,← ENNReal.eq_inv_of_mul_eq_one_left np,div_eq_mul_inv,← t]
      unfold base
      rw [mul_comm _ (treeWeight _ _),mul_assoc]

theorem independent_output (event : B → Prop) (h : P.Heap → Prop) :
    (∑' a : L.Walk G parent ss, if event a.output ∧ h (P.heap a.log) then
      price (draw w D) a.raw else 0) =
    (∑' a : L.Walk G parent ss, if event a.output then price (draw w D) a.raw else 0) *
    (∑' a : L.Walk G parent ss, if h (P.heap a.log) then price (draw w D) a.raw else 0) := by
  have e := independent_heap _ _ all (L.norm w D parent all total) event h
  let T := tagEquiv A G (L.spells parent) ss (fun _ => False) all (fun _ _ h => h)
  rw [← T.tsum_eq,← T.tsum_eq,← T.tsum_eq] at e
  simp only [L.factor w D parent]
  exact e

theorem independent_vector (event : B → Prop) (h : (V → Nat) → Prop) :
    (∑' a : L.Walk G parent ss, if event a.output ∧ h a.draws then
      price (draw w D) a.raw else 0) =
    (∑' a : L.Walk G parent ss, if event a.output then price (draw w D) a.raw else 0) *
    (∑' a : L.Walk G parent ss, if h a.draws then price (draw w D) a.raw else 0) := by
  have e := independent_counts _ _ all (L.norm w D parent all total) event h
  let T := tagEquiv A G (L.spells parent) ss (fun _ => False) all (fun _ _ h => h)
  rw [← T.tsum_eq,← T.tsum_eq,← T.tsum_eq] at e
  simp only [L.factor w D parent,StackRun.draws_tag]
  exact e

variable (parent' : B → V → Option E)
  (all' : ∀ v, v ∈ tt) (root : ∀ b, (G' b).next r = r)
  (stop : ∀ b, parent' b r = none)
  (same : ∀ b, treeWeight (parent' b) w = treeWeight (parent b) w)
  (nz : D r ≠ 0) (ft : D r ≠ ⊤)
  (skip : (∑' a : L.Skip G' parent' tt r, price (draw w D) a.raw) = 1)

include all' root stop same nz ft skip
omit all total in
theorem skipped_norm :
    (∑' a : A.Skipped G' tt r, a.weight (fun b => D r * base w D parent b) (L.q w D)) = 1 := by
  have closed : ∀ b v, v = r → (G' b).next v = r := by
    intro b v e; subst v; exact root b
  rw [← (tagEquiv A G' (L.spells parent') tt _ all' closed).tsum_eq]
  refine (tsum_congr ?_).trans skip
  intro a
  rw [L.factor_skip w D parent' a stop nz ft]
  simp only [Run.weight,base,same]
  rfl

theorem geometric_count (n : Nat) :
    (∑' a : L.Walk G parent ss, if a.draws r = n+1 then price (draw w D) a.raw else 0) =
    (1 - (D r)⁻¹)^n * (D r)⁻¹ := by
  have n' := L.skipped_norm w D parent parent' all' root stop same nz ft skip
  have e := draw_law _ _ all (L.norm w D parent all total) all' root n' n
  rw [← (tagEquiv A G (L.spells parent) ss _ all (fun _ _ h => h)).tsum_eq] at e
  simp only [StackRun.draws_tag,L.factor w D parent]
  exact e

theorem mean_count :
    (∑' n : Nat, ((n:ℝ≥0∞)+1) *
      ∑' a : L.Walk G parent ss, if a.draws r = n+1 then price (draw w D) a.raw else 0) =
      D r := by
  have n' := L.skipped_norm w D parent parent' all' root stop same nz ft skip
  have e := expected_draws _ _ all (L.norm w D parent all total) all' root n'
  refine (tsum_congr ?_).trans e
  intro n
  rw [← (tagEquiv A G (L.spells parent) ss _ all (fun _ _ h => h)).tsum_eq]
  simp only [StackRun.draws_tag,L.factor w D parent]
  rfl

end Letters
end
end Forest.Pieces.Turns
