import Concrete
import StackLaw

/-! Transport normalization along the raw-word map. The interface here
is combinatorial: the catalogue of local histories must present each
accepted labelled word exactly once. No probability, determinant, or
partition-function identities are required from that catalogue. -/
namespace Forest.Network
noncomputable section
open Classical
open scoped ENNReal
open Pieces Pieces.Turns

variable {V C E B : Type} [Fintype V] [Fintype E]
  {P : Pieces V C} {A : P.Turns} {N : Network V E} {L : A.Letters E}
  {G G' : B → ForestMap V} {par par' : B → V → Option E}
  {order order' : List V} {D : V → Prop} {v : V}

abbrev Words (N : Network V E) (s : Option (Live V)) :=
  {w // N.machine.Accept s w}

structure Code (N : Network V E) (L : A.Letters E)
    (G : B → ForestMap V) (par : B → V → Option E) (order : List V)
    (D : V → Prop) : Prop where
  nd : order.Nodup
  inj : Function.Injective (fun a : A.StackRun G (L.spells par) order D => a.raw)
  language : ∀ w, N.machine.Accept (Live.boot D order nd) w ↔
    ∃ a : A.StackRun G (L.spells par) order D, a.raw = w

namespace Code

theorem normalized (book : N.Code L G par order D) :
    (∑' a : A.StackRun G (L.spells par) order D,
      price (Letters.draw N.weight N.D) a.raw) = 1 :=
  N.machine.reindex N.rows N.descent _ _ book.inj book.language

def equivalence (book : N.Code L G par order D) :
    A.StackRun G (L.spells par) order D ≃ N.Words (Live.boot D order book.nd) :=
  Equiv.ofBijective (fun a => ⟨a.raw,(book.language _).mpr ⟨a,rfl⟩⟩)
    ⟨fun _ _ h => book.inj (congrArg Subtype.val h),by
      rintro ⟨w,h⟩
      obtain ⟨a,e⟩ := (book.language w).mp h
      exact ⟨a,Subtype.ext e⟩⟩

variable (book : N.Code L G par order (fun _ => False)) (all : ∀ x, x ∈ order)

include all

theorem forest_law (b : B) :
    (∑' a : N.Words (Live.boot (fun _ => False) order book.nd),
      if (book.equivalence.symm a).output = b
      then price (Letters.draw N.weight N.D) a.val else 0) =
    Letters.treeWeight (par b) N.weight / ∑' i, Letters.treeWeight (par i) N.weight := by
  rw [← book.equivalence.tsum_eq]
  simp only [Equiv.symm_apply_apply]
  exact L.forest_law N.weight N.D par all book.normalized b

include book

theorem independent (event : B → Prop) (h : P.Heap → Prop) :
    (∑' a : L.Walk G par order, if event a.output ∧ h (P.heap a.log) then
      price (Letters.draw N.weight N.D) a.raw else 0) =
    (∑' a : L.Walk G par order, if event a.output then
      price (Letters.draw N.weight N.D) a.raw else 0) *
    (∑' a : L.Walk G par order, if h (P.heap a.log) then
      price (Letters.draw N.weight N.D) a.raw else 0) :=
  L.independent_output N.weight N.D par all book.normalized event h

theorem independent_vector (event : B → Prop) (h : (V → Nat) → Prop) :
    (∑' a : L.Walk G par order, if event a.output ∧ h a.draws then
      price (Letters.draw N.weight N.D) a.raw else 0) =
    (∑' a : L.Walk G par order, if event a.output then
      price (Letters.draw N.weight N.D) a.raw else 0) *
    (∑' a : L.Walk G par order, if h a.draws then
      price (Letters.draw N.weight N.D) a.raw else 0) :=
  L.independent_vector N.weight N.D par all book.normalized event h

variable (skipped : N.Code L G' par' order' (fun x => x = v)) (all' : ∀ x, x ∈ order')
  (root : ∀ b, (G' b).next v = v) (stop : ∀ b, par' b v = none)
  (same : ∀ b, Letters.treeWeight (par' b) N.weight = Letters.treeWeight (par b) N.weight)
include skipped all' root stop same

theorem geometric (n : Nat) :
    (∑' a : N.Words (Live.boot (fun _ => False) order book.nd),
      if (a.val.map Prod.fst).count v = n+1 then price (Letters.draw N.weight N.D) a.val else 0) =
      (1 - (N.D v)⁻¹)^n * (N.D v)⁻¹ := by
  rw [← book.equivalence.tsum_eq]
  exact L.geometric_count N.weight N.D par all book.normalized par' all' root stop same
    (N.nonzero v) (N.bounded v) skipped.normalized n

theorem mean :
    (∑' n : Nat, ((n:ℝ≥0∞)+1) *
      ∑' a : N.Words (Live.boot (fun _ => False) order book.nd),
        if (a.val.map Prod.fst).count v = n+1 then price (Letters.draw N.weight N.D) a.val else 0) =
    N.D v := by
  refine (tsum_congr ?_).trans
    (L.mean_count N.weight N.D par all book.normalized par' all' root stop same
      (N.nonzero v) (N.bounded v) skipped.normalized)
  intro n
  rw [← book.equivalence.tsum_eq]
  rfl

end Code
end
end Forest.Network
