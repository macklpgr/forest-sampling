import Weights

/-! Normalized distributions on tagged histories. For the marginal count
law only, also normalize the sampler with the queried vertex first and
initially finished. Its forest orientation and order can differ. -/
namespace Forest.Pieces.Turns
noncomputable section
open Classical
open scoped ENNReal
variable {V C B : Type} {P : Pieces V C} {A : P.Turns} {F : B → ForestMap V}
  {D : V → Prop} {ss : List V}

def Run.weight (w : B → ℝ≥0∞) (q : C → ℝ≥0∞) (r : A.Run F ss D) :=
  w r.output * (r.log.map q).prod

theorem Run.weight_eq [Fintype V] (w : B → ℝ≥0∞) (q : C → ℝ≥0∞)
    (f : B → V → Option C → ℝ≥0∞)
    (fin : ∀ b, finalCost D (f b) = w b)
    (piece : ∀ b, piecesCost P (f b) = q) (r : A.Run F ss D) :
    cost (f r.output) r.tape = r.weight w q := by
  rw [r.factor,fin,piece]; rfl

abbrev Full (A : P.Turns) (F : B → ForestMap V) (ss : List V) :=
  A.Run F ss (fun _ => False)
abbrev Skipped (A : P.Turns) (F : B → ForestMap V) (ss : List V) (v : V) :=
  A.Run F ss (fun u => u = v)

variable (w : B → ℝ≥0∞) (q : C → ℝ≥0∞)
  (all : ∀ v, v ∈ ss) (norm : (∑' r : A.Full F ss, r.weight w q) = 1)

theorem normalized (all : ∀ v, v ∈ ss)
    (norm : (∑' r : A.Full F ss, r.weight w q) = 1) :
    (∑' z : B × P.Heap, w z.1 * mass q z.2) = 1 := by
  rw [← (fullEquiv A F ss all).tsum_eq]
  refine (tsum_congr ?_).trans norm
  intro r
  change w r.output * mass q (P.heap r.log) = _
  rw [heap_mass]; rfl

theorem skipped_mass {v : V} {d : ℝ≥0∞} (all : ∀ u, u ∈ ss)
    (root : ∀ b, (F b).next v = v)
    (skip : (∑' r : A.Skipped F ss v, r.weight (fun b => d * w b) q) = 1) :
    d * (∑' b, w b) * P.stage v q 0 = 1 := by
  unfold stage
  have e : d * (∑' b, w b) = ∑' b, d * w b := ENNReal.tsum_mul_left.symm
  rw [e,← product_mass,← (skipEquiv A F ss v all root).tsum_eq]
  refine (tsum_congr ?_).trans skip
  intro r
  change d * w r.output * mass q (P.heap r.log) = _
  rw [heap_mass]; rfl

include all norm

/-- The supplied forest mass w may include a common normalizing factor. -/
theorem output (b : B) :
    (∑' r : A.Full F ss, if r.output = b then r.weight w q else 0) =
      w b / ∑' a, w a := by
  have h := normalized w q all norm
  rw [← Forest.output_law w (mass q (P:=P)) h b]
  let event (z : B × P.Heap) := if z.1 = b then w z.1 * mass q z.2 else 0
  calc
    _ = ∑' z, event z := by
      rw [← (fullEquiv A F ss all).tsum_eq]
      apply tsum_congr
      intro r
      change _ = if r.output = b then w r.output * mass q (P.heap r.log) else 0
      rw [heap_mass]; rfl
    _ = _ := by
      rw [tsum_prod',tsum_comm]
      apply tsum_congr
      intro H
      rw [tsum_eq_single b]
      · simp [event]
      · intro a ne; simp [event,ne]

/-- Arbitrary predicates, including all events of the vector of counts. -/
theorem independent_heap (a : B → Prop) (h : P.Heap → Prop) :
    (∑' r : A.Full F ss, if a r.output ∧ h (P.heap r.log) then r.weight w q else 0) =
    (∑' r : A.Full F ss, if a r.output then r.weight w q else 0) *
    (∑' r : A.Full F ss, if h (P.heap r.log) then r.weight w q else 0) := by
  have e := Forest.independent w (mass q (P:=P)) (normalized w q all norm) a h
  let E := fullEquiv A F ss all
  rw [← E.tsum_eq,← E.tsum_eq,← E.tsum_eq] at e
  have eq (r : A.Full F ss) : E r = (r.output,P.heap r.log) := rfl
  simp only [eq,heap_mass] at e
  exact e

theorem independent_counts (a : B → Prop) (h : (V → Nat) → Prop) :
    (∑' r : A.Full F ss, if a r.output ∧ h r.draws then r.weight w q else 0) =
    (∑' r : A.Full F ss, if a r.output then r.weight w q else 0) *
    (∑' r : A.Full F ss, if h r.draws then r.weight w q else 0) := by
  have e := independent_heap w q all norm a (fun H => h (fun u => (H.queue u).length+1))
  have eq (r : A.Full F ss) : r.draws = fun u => ((P.heap r.log).queue u).length + 1 :=
    funext r.full_draws
  simp only [eq]
  exact e

variable {v : V} {d : ℝ≥0∞} {G : B → ForestMap V} {tt : List V}

omit norm in
theorem count_event (v : V) (n : Nat) :
    (∑' r : A.Full F ss, if r.draws v = n+1 then r.weight w q else 0) =
    P.countMass v q (∑' b, w b) n := by
  let event (z : B × P.Heap) :=
    if (z.2.queue v).length = n then w z.1 * mass q z.2 else 0
  rw [countMass_event]
  calc
    _ = ∑' z, event z := by
      rw [← (fullEquiv A F ss all).tsum_eq]
      apply tsum_congr
      intro r
      change _ = if (P.trace r.log v).length = n then w r.output * mass q (P.heap r.log) else 0
      simp [r.full_draws,Run.weight]
    _ = _ := by
      rw [tsum_prod',tsum_comm]
      apply tsum_congr
      intro H
      by_cases e : (H.queue v).length = n <;> simp [event,e,ENNReal.tsum_mul_right]

variable (all' : ∀ u, u ∈ tt) (root : ∀ b, (G b).next v = v)
    (skip : (∑' r : A.Skipped G tt v, r.weight (fun b => d * w b) q) = 1)
include all' root skip

theorem draw_law (n : Nat) :
    (∑' r : A.Full F ss, if r.draws v = n+1 then r.weight w q else 0) =
    (1 - d⁻¹)^n * d⁻¹ := by
  have h := normalized w q all norm
  rw [product_mass] at h
  rw [count_event w q all,geometric q v h (skipped_mass w q all' root skip)]

theorem expected_draws :
    (∑' n : Nat, ((n:ℝ≥0∞) + 1) *
      ∑' r : A.Full F ss, if r.draws v = n+1 then r.weight w q else 0) = d := by
  have h := normalized w q all norm
  rw [product_mass] at h
  simp only [count_event w q all]
  exact mean q v h (skipped_mass w q all' root skip)

end
end Forest.Pieces.Turns
