import GraphCatalogue
import Saved

/-! Sampling unrooted acyclic edge sets. The alphabet and forest
catalogues are constructed from the graph. The observable output is the
set of edge labels committed on the raw instruction tape. -/
namespace Forest.Network
noncomputable section
open Classical
open scoped ENNReal
open Pieces Pieces.Turns
variable {V E : Type} [Fintype V] [Fintype E] {N : Network V E}

/-- Accepted words include their sites. The initial frozen set is empty. -/
abbrev Histories (N : Network V E) (o : Order V) :=
  N.Words (Live.boot (fun _ => False) o.vertices o.once)

def out (N : Network V E) (o : Order V) (w : Tape V E) :=
  N.saved (Live.boot (fun _ => False) o.vertices o.once) [] w

def probability (N : Network V E) (w : Tape V E) :=
  price (Letters.draw N.weight N.D) w

def partition (N : Network V E) :=
  ∑' b : N.Unrooted, ∏ e ∈ b.val, N.weight e

def number (w : Tape V E) (x : V) := (w.map Prod.fst).count x

theorem normalized (N : Network V E) (o : Order V) :
    (∑' r : N.Histories o, N.probability r.val) = 1 :=
  N.normalized_words _

namespace Undirected
variable (U : N.Undirected) (o : Order V)

def pairs : N.Histories o ≃ N.Unrooted × N.pieces.Heap :=
  (U.full o).bijection.trans (Equiv.prodCongr (Equiv.refl _) (allHeaps N.pieces))

theorem pairs_tag (run : U.letters.Walk (U.roots o) (U.parent o) o.vertices) :
    U.pairs o ((U.full o).code.equivalence run) = (run.output,N.pieces.heap run.log) := by
  let c := U.full o
  let e := c.code.equivalence
  change ((stackEquiv _ _ _ _ _ c.all (fun _ _ h => h) (e.symm (e run))).1,
    (stackEquiv _ _ _ _ _ c.all (fun _ _ h => h) (e.symm (e run))).2.val) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Raw probability for the unique word producing a given pair. -/
theorem joint (f : N.Unrooted) (h : N.pieces.Heap) :
    N.probability ((U.pairs o).symm (f,h)).val =
      (∏ v, (N.D v)⁻¹) * (∏ e ∈ f.val, N.weight e) * mass (U.letters.q N.weight N.D) h := by
  let e := (U.full o).code.equivalence
  obtain ⟨run,eq⟩ := e.surjective ((U.pairs o).symm (f,h))
  have p := (U.pairs_tag o run).symm.trans
    ((congrArg (U.pairs o) eq).trans ((U.pairs o).apply_symm_apply (f,h)))
  obtain ⟨ef,eh⟩ := Prod.mk.inj p
  rw [← eq,← ef,← eh,heap_mass,← U.edge_weight o.inj run.output]
  exact U.letters.factor N.weight N.D (U.parent o) run

theorem saved_output (r : N.Histories o) : N.out o r.val = (U.pairs o r).1.val := by
  let c := U.full o
  let e := c.code.equivalence
  obtain ⟨run,rfl⟩ := e.surjective r
  let b := run.output
  have decoded := decode_blocks (c.edges b) c.arrows run.history (c.orientation b) o.once
  have result := decoded.saved o.once
  have empty : committed (fun _ => False) (U.parent o b) = ∅ := by simp [committed]
  rw [empty,Finset.empty_union] at result
  have eq := U.pairs_tag o run
  change U.pairs o (e run) = (b,N.pieces.heap run.log) at eq
  rw [eq]
  exact result.trans (U.recover o.inj b)

include U

theorem acyclic_output (r : N.Histories o) : N.Acyclic (N.out o r.val) := by
  rw [U.saved_output]
  exact (U.pairs o r).1.property

/-- Probability of the actual set of committed labels, including the
zero probability of a cyclic set. -/
theorem output (s : Finset E) :
    (∑' r : N.Histories o, if N.out o r.val = s then N.probability r.val else 0) =
      if N.Acyclic s then (∏ e ∈ s, N.weight e) / N.partition else 0 := by
  by_cases ac : N.Acyclic s
  · rw [ite_eq_left ac]
    let b : N.Unrooted := ⟨s,ac⟩
    have result := (U.full o).output b
    have prodEq (f : N.Unrooted) : Letters.treeWeight (U.parent o f) N.weight =
        ∏ e ∈ f.val, N.weight e := U.edge_weight o.inj f
    simp only [prodEq] at result
    refine (tsum_congr ?_).trans result
    intro r
    have cond : N.out o r.val = s ↔ ((U.full o).bijection r).1 = b := by
      rw [U.saved_output]
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    by_cases h : N.out o r.val = s
    · rw [ite_eq_left h,ite_eq_left (cond.mp h)];rfl
    · rw [ite_eq_right h,ite_eq_right (mt cond.mpr h)]
  · have ne (r : N.Histories o) : N.out o r.val ≠ s :=
      fun h => ac (h ▸ U.acyclic_output o r)
    simp [ne,ac]

theorem independent_heap (event : Finset E → Prop) (h : N.pieces.Heap → Prop) :
    (∑' r : N.Histories o, if event (N.out o r.val) ∧ h (U.pairs o r).2 then
      N.probability r.val else 0) =
    (∑' r : N.Histories o, if event (N.out o r.val) then N.probability r.val else 0) *
    (∑' r : N.Histories o, if h (U.pairs o r).2 then N.probability r.val else 0) := by
  simp only [U.saved_output]
  exact (U.full o).independence (fun b => event b.val) h

theorem independent_counts (event : Finset E → Prop) (h : (V → Nat) → Prop) :
    (∑' r : N.Histories o, if event (N.out o r.val) ∧ h (number r.val) then
      N.probability r.val else 0) =
    (∑' r : N.Histories o, if event (N.out o r.val) then N.probability r.val else 0) *
    (∑' r : N.Histories o, if h (number r.val) then N.probability r.val else 0) := by
  simp only [U.saved_output]
  exact (U.full o).vector_independence (fun b => event b.val) h

theorem counts (r : N.Histories o) (v : V) :
    number r.val v = ((U.pairs o r).2.queue v).length + 1 :=
  (U.full o).counts r v

theorem geometric (v : V) (n : Nat) :
    (∑' r : N.Histories o, if number r.val v = n+1 then N.probability r.val else 0) =
      (1 - (N.D v)⁻¹)^n * (N.D v)⁻¹ :=
  (U.full o).geometric (U.skipped o v) (U.reorient o (o.first v)) n

theorem mean (v : V) :
    (∑' n : Nat, ((n:ℝ≥0∞)+1) *
      ∑' r : N.Histories o, if number r.val v = n+1 then N.probability r.val else 0) = N.D v :=
  (U.full o).mean (U.skipped o v) (U.reorient o (o.first v))

end Undirected
end
end Forest.Network
