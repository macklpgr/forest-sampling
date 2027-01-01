import Position
import Letters

/-! The unweighted process is obtained by giving each retained edge
weight 1. Parallel labels are distinct actions. Invalid actions have
probability zero and cannot occur in accepted words. -/
namespace Forest
noncomputable section
open Classical
open scoped ENNReal
variable {V E : Type}

/-- A partial endpoint reversal by label. Different labels can join
the same vertices. The absorption proof also works for directed inputs. -/
structure Network (V E : Type) where
  other : V → E → Option V
  loopless : ∀ v e, other v e ≠ some v
  weight : E → ℝ≥0∞
  finite : ∀ e, weight e ≠ ⊤

namespace Network
variable (N : Network V E) [Fintype E]
open Pieces.Turns

def D (v : V) := 1 + ∑ e, if N.other v e ≠ none then N.weight e else 0

theorem nonzero (v : V) : N.D v ≠ 0 := by simp [D]

theorem bounded (v : V) : N.D v ≠ ⊤ := by
  unfold D
  apply ENNReal.add_ne_top.mpr
  refine ⟨by simp, ENNReal.sum_ne_top.mpr ?_⟩
  intro e _
  split
  · exact N.finite e
  · simp

def machine : Machine (Option (Live V)) (V × Option E) where
  done s := s = none
  legal s a :=
    match s with
    | none => False
    | some t => a.1 = t.tip ∧ ∀ e, a.2 = some e → N.other t.tip e ≠ none
  step s a :=
    match s,a.2 with
    | none,_ => none
    | some t,none => t.pop
    | some t,some e =>
      match N.other t.tip e with
      | none => some t
      | some x => t.move x
  weight a := Letters.draw N.weight N.D a.1 a.2

@[simp] theorem pop_prob (s : Live V) : N.machine.prob (some s) (s.tip,none) =
    (N.D s.tip)⁻¹ := by simp [Machine.prob,machine,Letters.draw]

theorem rows [Fintype V] : N.machine.Stochastic := by
  rintro (_|s) h
  · exact (h rfl).elim
  rw [Fintype.sum_prod_type,Finset.sum_eq_single s.tip]
  · rw [Fintype.sum_option,pop_prob]
    have term (e : E) : N.machine.prob (some s) (s.tip,some e) =
        (if N.other s.tip e ≠ none then N.weight e else 0) * (N.D s.tip)⁻¹ := by
      by_cases a : N.other s.tip e = none <;> simp [Machine.prob,machine,Letters.draw,a]
    simp only [term,← Finset.sum_mul]
    have eq := ENNReal.mul_inv_cancel (N.nonzero s.tip) (N.bounded s.tip)
    conv_lhs => lhs; rw [← one_mul (N.D s.tip)⁻¹]
    rw [← add_mul]
    exact eq
  · intro v _ hv
    simp [Machine.prob,machine,hv]
  · simp

theorem descent : N.machine.Escape Live.rank := by
  rintro (_|s) h
  · exact (h rfl).elim
  refine ⟨(s.tip,none),?_,s.pop_rank⟩
  rw [N.pop_prob,ENNReal.inv_ne_zero]
  exact N.bounded _

/-- Almost-sure termination for every starting position, including
any initially finished set. -/
theorem terminate [Fintype V] (s : Option (Live V)) :
    (∑' w, N.machine.pay s w) = 1 :=
  N.machine.absorption N.rows N.descent s

theorem normalized_words [Fintype V] (s : Option (Live V)) :
    (∑' w : {t // N.machine.Accept s t}, price (Letters.draw N.weight N.D) w.val) = 1 := by
  exact N.machine.reindex N.rows N.descent s Subtype.val Subtype.val_injective
    (fun w => ⟨fun h => ⟨⟨w,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩)

@[simp] theorem terminal (w : List (V × Option E)) :
    N.machine.Accept none w ↔ w = [] := by
  cases w <;> simp [Machine.Accept,machine]

theorem accept_pop (s : Live V) (w : List (V × Option E)) :
    N.machine.Accept (some s) ((s.tip,none)::w) ↔ N.machine.Accept s.pop w := by
  simp [Machine.Accept,machine]

theorem accept_edge (s : Live V) (w : List (V × Option E)) {e : E} {x : V}
    (h : N.other s.tip e = some x) :
    N.machine.Accept (some s) ((s.tip,some e)::w) ↔ N.machine.Accept (s.move x) w := by
  simp [Machine.Accept,machine,h]

end Network
end
end Forest
