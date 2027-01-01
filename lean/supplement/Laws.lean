import Renewal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Countably supported laws are expressed as sums of masses in the extended
nonnegative reals. No interchange requires a finiteness assumption. -/
namespace Forest
noncomputable section
open Classical
open scoped ENNReal
variable {V C B T : Type} {P : Pieces V C}

/-- Tonelli in the form needed for arbitrary pairs of events. -/
theorem product_mass (w : B → ℝ≥0∞) (q : T → ℝ≥0∞) :
    (∑' t : B × T, w t.1 * q t.2) = (∑' b, w b) * ∑' t, q t := by
  rw [tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem output_law (w : B → ℝ≥0∞) (q : T → ℝ≥0∞)
    (total : (∑' t : B × T, w t.1 * q t.2) = 1) (b : B) :
    (∑' t, w b * q t) = w b / ∑' a, w a := by
  rw [product_mass, mul_comm] at total
  rw [ENNReal.tsum_mul_left, ENNReal.eq_inv_of_mul_eq_one_left total, div_eq_mul_inv]

theorem independent (w : B → ℝ≥0∞) (q : T → ℝ≥0∞)
    (total : (∑' t : B × T, w t.1 * q t.2) = 1) (a : B → Prop) (d : T → Prop) :
    (∑' t : B × T, if a t.1 ∧ d t.2 then w t.1 * q t.2 else 0) =
    (∑' t : B × T, if a t.1 then w t.1 * q t.2 else 0) *
    (∑' t : B × T, if d t.2 then w t.1 * q t.2 else 0) := by
  let u (b : B) := if a b then w b else 0
  let v (t : T) := if d t then q t else 0
  have hu (p : B × T) : (if a p.1 then w p.1 * q p.2 else 0) =
      u p.1 * q p.2 := by by_cases h : a p.1 <;> simp [u,h]
  have hv (p : B × T) : (if d p.2 then w p.1 * q p.2 else 0) =
      w p.1 * v p.2 := by by_cases h : d p.2 <;> simp [v,h]
  have huv (p : B × T) : (if a p.1 ∧ d p.2 then w p.1 * q p.2 else 0) =
      u p.1 * v p.2 := by
    by_cases h : a p.1 <;> by_cases k : d p.2 <;> simp [u,v,h,k]
  simp only [huv, hu, hv]
  rw [product_mass,product_mass,product_mass]
  rw [product_mass,mul_comm] at total
  rw [mul_assoc,← mul_assoc (∑' t, q t),total,one_mul]

namespace Pieces
variable (q : C → ℝ≥0∞)
def mass (q : C → ℝ≥0∞) (H : P.Heap) := (H.word.map q).prod

@[simp] theorem heap_mass (l : List C) :
    mass q (P.heap l) = (l.map q).prod :=
  ((P.word_same l).swap.perm.map q).prod_eq

def stage (P : Pieces V C) (v : V) (q : C → ℝ≥0∞) (n : Nat) :=
  ∑' t : P.Height v n, mass q t.val
def renewal (P : Pieces V C) (v : V) (q : C → ℝ≥0∞) :=
  ∑' t : P.Pyramid v, mass q t.val

theorem stage_next (v : V) (n : Nat) :
    P.stage v q (n+1) = P.renewal v q * P.stage v q n := by
  let e := Equiv.ofBijective _ (P.cut_bijective v n)
  unfold stage renewal
  rw [← e.tsum_eq,← product_mass]
  apply tsum_congr
  intro p
  change mass q (P.heap (p.1.val.word ++ p.2.val.word)) = _
  rw [heap_mass,List.map_append,List.prod_append]
  rfl

theorem sum_stage (v : V) :
    ∑' n, P.stage v q n = ∑' t : P.Heap, mass q t := by
  let e := Equiv.sigmaFiberEquiv (fun H : P.Heap => (H.queue v).length)
  rw [← e.tsum_eq (mass q), tsum_sigma']
  rfl

def countMass (P : Pieces V C) (v : V) (q : C → ℝ≥0∞) (scale : ℝ≥0∞) (n : Nat) :=
  scale * P.stage v q n

theorem countMass_event (v : V) (scale : ℝ≥0∞) (n : Nat) :
    P.countMass v q scale n =
    ∑' t : P.Heap, if (t.queue v).length = n then scale * mass q t else 0 := by
  have h := tsum_subtype { t : P.Heap | (t.queue v).length = n } (fun t => scale * mass q t)
  unfold countMass stage
  rw [← ENNReal.tsum_mul_left]
  refine h.trans (tsum_congr ?_)
  intro t
  by_cases e : (t.queue v).length = n <;> simp [Set.indicator,e]

theorem mass_total (v : V) {scale : ℝ≥0∞}
    (norm : scale * (∑' t : P.Heap, mass q t) = 1) :
    ∑' n, P.countMass v q scale n = 1 := by
  unfold countMass
  rw [ENNReal.tsum_mul_left,sum_stage,norm]

theorem count_next (v : V) (scale : ℝ≥0∞) (n : Nat) :
    P.countMass v q scale (n+1) = P.renewal v q * P.countMass v q scale n := by
  unfold countMass
  rw [stage_next,mul_left_comm]

theorem rate (v : V) {scale : ℝ≥0∞}
    (norm : scale * (∑' t : P.Heap, mass q t) = 1) :
    P.renewal v q = 1 - P.countMass v q scale 0 := by
  have h := mass_total q v norm
  have hs := h
  rw [tsum_eq_zero_add' CompleteLattice.summable] at hs
  simp only [count_next,ENNReal.tsum_mul_left,h,mul_one] at hs
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm ..).trans hs)

theorem geometric (v : V) {scale D : ℝ≥0∞}
    (norm : scale * (∑' t : P.Heap, mass q t) = 1)
    (skip : D * scale * P.stage v q 0 = 1) (n : Nat) :
    P.countMass v q scale n = (1 - D⁻¹)^n * D⁻¹ := by
  have h0 : P.countMass v q scale 0 = D⁻¹ := by
    rw [mul_assoc,mul_comm] at skip
    exact ENNReal.eq_inv_of_mul_eq_one_left skip
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [count_next,rate q v norm,h0,ih,pow_succ',mul_assoc]

/-- Tail-sum calculation avoids any appeal to finite mean in advance. -/
theorem mean (v : V) {scale D : ℝ≥0∞}
    (norm : scale * (∑' t : P.Heap, mass q t) = 1)
    (skip : D * scale * P.stage v q 0 = 1) :
    (∑' n : Nat, ((n:ℝ≥0∞)+1) * P.countMass v q scale n) = D := by
  let p := P.countMass v q scale
  let tail (k : Nat) := ∑' n : Nat, if k ≤ n then p n else 0
  have hp : ∑' n, p n = 1 := mass_total q v norm
  have h0 : p 0 = D⁻¹ := by simpa using geometric q v norm skip 0
  have hnext (k : Nat) : tail (k+1) = P.renewal v q * tail k := by
    unfold tail
    rw [tsum_eq_zero_add' CompleteLattice.summable,← ENNReal.tsum_mul_left]
    simp only [show ¬k+1 ≤ 0 by omega, ↓reduceIte, zero_add, Nat.succ_le_succ_iff]
    apply tsum_congr
    intro n
    by_cases h : k ≤ n
    · simp [h,p,count_next]
    · simp [h]
  have bridge (k : Nat) : tail k * D⁻¹ = p k := by
    induction k with
    | zero => simp [tail,hp,h0]
    | succ k ih =>
      rw [hnext,mul_assoc,ih]
      exact (count_next q v scale k).symm
  have cnt (n : Nat) :
      ((n:ℝ≥0∞)+1) * p n = ∑' k : Nat, if k ≤ n then p n else 0 := by
    rw [tsum_eq_sum (s:=Finset.range (n+1)) (by
      intro b hb
      simp [Finset.mem_range] at hb
      simp [show ¬ b ≤ n by omega])]
    rw [Finset.sum_congr (s₂ := Finset.range (n+1)) (g := fun _ => p n)
      rfl (fun i hi => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
    simp
  have hmass : (∑' k, tail k) * D⁻¹ = 1 := by
    rw [← ENNReal.tsum_mul_right]
    simp only [bridge,hp]
  change (∑' n : Nat, ((n:ℝ≥0∞)+1) * p n) = D
  simp only [cnt]
  rw [tsum_comm]
  simpa using ENNReal.eq_inv_of_mul_eq_one_left hmass

end Pieces
end
end Forest
