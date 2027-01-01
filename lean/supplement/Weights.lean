import Runs
import Laws

namespace Forest.Pieces.Turns
noncomputable section
open Classical
open scoped ENNReal
variable {V C B : Type} {P : Pieces V C} {A : P.Turns} {F : B → ForestMap V}
  {D : V → Prop} {ss : List V}

def avoidEquiv (P : Pieces V C) (r : V) :
    P.Allowed (fun v => v = r) ≃ P.Height r 0 where
  toFun H := ⟨H.val,by rw [H.property r rfl]; rfl⟩
  invFun H := ⟨H.val,fun v hv => by rw [hv]; exact List.length_eq_zero_iff.mp H.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def skipEquiv (A : P.Turns) (F : B → ForestMap V) (ss : List V) (r : V)
    (all : ∀ v, v ∈ ss) (root : ∀ b, (F b).next r = r) :
    A.Run F ss (fun v => v = r) ≃ B × P.Height r 0 :=
  (runEquiv A F ss (fun v => v = r) all (by
    intro b v h; change v = r at h; subst v; exact root b)).trans
      (Equiv.prodCongr (Equiv.refl _) (avoidEquiv P r))

variable [Fintype V]

/-- The cost at each tagged entry. For a dimer the two factors are grouped
before comparing to the untagged edge and pop weights. -/
def cost (w : V → Option C → ℝ≥0∞) (t : List (V × Option C)) :=
  (t.map (fun z => w z.1 z.2)).prod

def piecesCost (P : Pieces V C) (w : V → Option C → ℝ≥0∞) (c : C) :=
  ∏ v, if P.hits c v then w v (some c) else 1

def finalCost (D : V → Prop) (w : V → Option C → ℝ≥0∞) :=
  ∏ v, if D v then 1 else w v none

theorem cost_by_vertex (w : V → Option C → ℝ≥0∞) (t : List (V × Option C)) :
    cost w t = ∏ v, ((marks v t).map (w v)).prod := by
  induction t with
  | nil => simp [cost,marks]
  | cons a t ih =>
    have m (v : V) : ((marks v (a::t)).map (w v)).prod =
        (if a.1 = v then w a.1 a.2 else 1) * ((marks v t).map (w v)).prod := by
      by_cases h : a.1 = v
      · subst v; simp [marks]
      · simp [marks,h]
    change w a.1 a.2 * cost w t = _
    simp only [m,Finset.prod_mul_distrib,ih]
    simp

theorem pieces_by_vertex (w : V → Option C → ℝ≥0∞) (l : List C) :
    (l.map (piecesCost P w)).prod =
      ∏ v, ((P.trace l v).map (fun c => w v (some c))).prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have h (v : V) : ((P.trace (c::l) v).map (fun a => w v (some a))).prod =
        (if P.hits c v then w v (some c) else 1) *
          ((P.trace l v).map (fun a => w v (some a))).prod := by
      by_cases e : P.hits c v <;> simp [e]
    simp only [List.map_cons,List.prod_cons,h,Finset.prod_mul_distrib,ih,piecesCost]

/-- Factorization is proved by multiplying over the tagged departures in
their chronological order and applying the ordered conservation identity. -/
theorem Run.factor (r : A.Run F ss D) (w : V → Option C → ℝ≥0∞) :
    cost w r.tape = finalCost D w * (r.log.map (piecesCost P w)).prod := by
  rw [cost_by_vertex,pieces_by_vertex,mul_comm]
  unfold finalCost
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have hm : marks v r.tape =
      (P.trace r.log v).map some ++ (if D v then [] else [none]) := by
    simpa [read,marks] using r.history.conserve v
  rw [hm]
  by_cases h : D v <;> simp [h,Function.comp_def]

end
end Forest.Pieces.Turns
