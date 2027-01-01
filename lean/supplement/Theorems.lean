import Completeness

/-! Public statements. Hypotheses here are entirely about static graph
and catalogue data. There is no assumption involving legal words, their
total mass, or the execution of the sampler. -/
namespace Forest.Network
noncomputable section
open Classical
open scoped ENNReal
open Pieces Pieces.Turns

variable {V E B C : Type} {P : Pieces V C} {A : P.Turns}
    {N : Network V E} {L : A.Letters E}
    {G G' : B → ForestMap V} {par par' : B → V → Option E}
    {order order' : List V} {D : V → Prop} {v : V}

/-- A forest catalogue and an erasure catalogue for one vertex order.
The initially frozen predicate D is empty or a single root in applications. -/
structure Catalogue (N : Network V E) (L : A.Letters E) (G : B → ForestMap V)
    (par : B → V → Option E) (order : List V) (D : V → Prop) where
  rank : V → Nat
  all : ∀ v, v ∈ order
  once : order.Nodup
  edges : ∀ b, N.ParentEdges (G b) (par b)
  orientation : ∀ b, Ordered (G b) rank D order
  distinct : Distinct D par
  forests : N.AllForests D order par
  arrows : N.CycleEdges L
  unique : Named L
  pieces : N.AllPieces L

namespace Catalogue
variable [Fintype V] [Fintype E]

theorem code (c : N.Catalogue L G par order D) : N.Code L G par order D :=
  catalogue_code c.edges c.arrows c.orientation c.once c.unique c.distinct c.pieces c.forests

theorem normalization (c : N.Catalogue L G par order D) :
    (∑' r : A.StackRun G (L.spells par) order D, price (Letters.draw N.weight N.D) r.raw) = 1 :=
  c.code.normalized

/-- Bijection between actual finite accepted words and pairs of a forest
and a heap avoiding the initially finished set. -/
def bijection (c : N.Catalogue L G par order D) :
    N.Words (Live.boot D order c.once) ≃ B × P.Allowed D :=
  c.code.equivalence.symm.trans (stackEquiv A G _ order D c.all
    (fun b => (c.orientation b).closed))

variable (c : N.Catalogue L G par order (fun _ => False))

theorem output (b : B) :
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if (c.bijection a).1 = b then price (Letters.draw N.weight N.D) a.val else 0) =
    Letters.treeWeight (par b) N.weight / ∑' i, Letters.treeWeight (par i) N.weight :=
  c.code.forest_law c.all b

theorem independence (event : B → Prop) (h : P.Heap → Prop) :
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if event (c.bijection a).1 ∧ h (c.bijection a).2.val then
        price (Letters.draw N.weight N.D) a.val else 0) =
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if event (c.bijection a).1 then price (Letters.draw N.weight N.D) a.val else 0) *
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if h (c.bijection a).2.val then price (Letters.draw N.weight N.D) a.val else 0) := by
  let e := c.code.equivalence
  rw [← e.tsum_eq,← e.tsum_eq,← e.tsum_eq]
  have ident (r : L.Walk G par order) :
      c.bijection (e r) = (r.output,⟨P.heap r.log,r.history.avoid⟩) := by
    change stackEquiv _ _ _ _ _ _ _ (e.symm (e r)) = _
    rw [Equiv.symm_apply_apply]; rfl
  simp only [ident]
  exact c.code.independent c.all event h

theorem counts (a : N.Words (Live.boot (fun _ => False) order c.once)) (x : V) :
    (a.val.map Prod.fst).count x = ((c.bijection a).2.val.queue x).length + 1 := by
  let e := c.code.equivalence
  obtain ⟨r,rfl⟩ := e.surjective a
  change r.draws x = (((stackEquiv _ _ _ _ _ _ _
    (e.symm (e r))).2.val.queue x).length + 1)
  rw [Equiv.symm_apply_apply,r.draws_eq,ite_eq_right (show ¬False by simp)]
  rfl

theorem vector_independence (event : B → Prop) (h : (V → Nat) → Prop) :
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if event (c.bijection a).1 ∧ h (fun x => (a.val.map Prod.fst).count x) then
        price (Letters.draw N.weight N.D) a.val else 0) =
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if event (c.bijection a).1 then price (Letters.draw N.weight N.D) a.val else 0) *
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if h (fun x => (a.val.map Prod.fst).count x) then
        price (Letters.draw N.weight N.D) a.val else 0) := by
  simp only [c.counts]
  exact c.independence event (fun H => h (fun x => (H.queue x).length + 1))

omit [Fintype V] [Fintype E] in
theorem frozen_root (skipped : N.Catalogue L G' par' order' (fun x => x = v)) (b : B) :
    (G' b).next v = v := (skipped.orientation b).closed v rfl

omit [Fintype V] [Fintype E] in
theorem frozen_stop (skipped : N.Catalogue L G' par' order' (fun x => x = v)) (b : B) :
    par' b v = none := (skipped.edges b v).1 (skipped.frozen_root b)

variable (skipped : N.Catalogue L G' par' order' (fun x => x = v))
  (same : ∀ b, Letters.treeWeight (par' b) N.weight = Letters.treeWeight (par b) N.weight)
include skipped same

theorem geometric (n : Nat) :
    (∑' a : N.Words (Live.boot (fun _ => False) order c.once),
      if (a.val.map Prod.fst).count v = n+1 then price (Letters.draw N.weight N.D) a.val else 0) =
      (1 - (N.D v)⁻¹)^n * (N.D v)⁻¹ :=
  c.code.geometric c.all skipped.code skipped.all skipped.frozen_root skipped.frozen_stop same n

theorem mean :
    (∑' n : Nat, ((n:ℝ≥0∞)+1) *
      ∑' a : N.Words (Live.boot (fun _ => False) order c.once),
        if (a.val.map Prod.fst).count v = n+1 then price (Letters.draw N.weight N.D) a.val else 0) =
    N.D v :=
  c.code.mean c.all skipped.code skipped.all skipped.frozen_root skipped.frozen_stop same

end Catalogue
end
end Forest.Network
