import PinForests
import PinTransform
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Compute the enlarged partition function as a product of independent
choices of marks inside the components of each original forest. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network
open scoped ENNReal

variable {V E : Type} (G : Multigraph V E) (s : Finset E)

def connectivity : Setoid V where
  r := G.network.Linked s
  iseqv := ⟨Linked.refl _ _,fun h => h.symm G.undirected,fun h k => h.trans k⟩

abbrev Component := Quotient (G.connectivity s)

def component (x : V) : G.Component s := Quotient.mk _ x

theorem same_component (x y : V) :
    G.component s x = G.component s y ↔ G.network.Linked s x y :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := G.connectivity s) (a := x) (b := y) h⟩

abbrev Member (c : G.Component s) := {x : V // G.component s x = c}

namespace Pin

abbrev Selection := (c : G.Component s) → Option (G.Member s c)

def select (t : Marks G s) : Selection G s :=
  fun c => if h : ∃ x : G.Member s c, x.val ∈ t.val then some h.choose else none

theorem select_iff (t : Marks G s) (c : G.Component s) (x : G.Member s c) :
    select G s t c = some x ↔ x.val ∈ t.val := by
  unfold select
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hx
      exact Subtype.ext (t.property _ h.choose_spec _ hx ((G.same_component s ..).mp
        (h.choose.property.trans x.property.symm)))
  · rename_i h
    exact ⟨fun e => by contradiction, fun hx => (h ⟨x,hx⟩).elim⟩

variable [Fintype V]

def selectionEquiv : Marks G s ≃ Selection G s :=
  Equiv.ofBijective (select G s) (by
    constructor
    · intro t u eq
      apply Subtype.ext
      ext x
      rw [← select_iff G s t (G.component s x) ⟨x,rfl⟩,eq,select_iff]
    · intro a
      let t := Finset.univ.filter (fun x => a (G.component s x) = some ⟨x,rfl⟩)
      have mem (c : G.Component s) (x : G.Member s c) : x.val ∈ t ↔ a c = some x := by
        obtain ⟨x,rfl⟩ := x
        simp [t]
      have sep : G.Separated s t := by
        intro x hx y hy path
        have e := (G.same_component s x y).mpr path
        have h := (mem _ ⟨x,rfl⟩).mp hx
        have k := (mem _ ⟨y,e.symm⟩).mp hy
        exact congrArg Subtype.val (Option.some.inj (h.symm.trans k))
      refine ⟨⟨t,sep⟩,?_⟩
      funext c
      apply Option.ext
      intro x
      exact (select_iff G s _ c x).trans (mem c x))

variable (p : V → ℝ≥0∞)

def choiceWeight (c : G.Component s) (opt : Option (G.Member s c)) :=
  opt.elim 1 (fun x => p x.val)

theorem choice_prod (t : Marks G s) :
    (∏ x ∈ t.val, p x) =
      ∏ c, choiceWeight G s p c (selectionEquiv G s t c) := by
  rw [← Finset.prod_fiberwise t.val (G.component s) p]
  apply Finset.prod_congr rfl
  intro c _
  change _ = choiceWeight G s p c (select G s t c)
  cases h : select G s t c with
  | none =>
    have empty : t.val.filter (fun x => G.component s x = c) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
      have a := (select_iff G s t c ⟨x,e⟩).mpr m
      rw [h] at a
      contradiction
    rw [empty,Finset.prod_empty]; rfl
  | some x =>
    have one : t.val.filter (fun y => G.component s y = c) = {x.val} := by
      ext y
      rw [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨m,e⟩
        have a := (select_iff G s t c ⟨y,e⟩).mpr m
        exact congrArg Subtype.val (Option.some.inj (a.symm.trans h))
      · rintro rfl
        exact ⟨(select_iff G s t c x).mp h,x.property⟩
    rw [one,Finset.prod_singleton]; rfl

theorem choice_sum :
    (∑' t : Marks G s, ∏ x ∈ t.val, p x) =
      ∏ c : G.Component s, (1 + ∑ x : G.Member s c, p x.val) := by
  have localSum (c : G.Component s) :
      1 + (∑ x : G.Member s c, p x.val) = ∑ u, choiceWeight G s p c u := by
    rw [Fintype.sum_option]; rfl
  simp only [localSum]
  rw [tsum_fintype,Fintype.prod_sum,← (selectionEquiv G s).sum_comp]
  exact Finset.sum_congr rfl (fun t _ => choice_prod G s p t)

end Pin

variable [Fintype V] [Fintype E] (p : V → ℝ≥0∞)

/-- The component formula for Z(p), expressed entirely on the input graph. -/
def componentPartition :=
  ∑ b : G.network.Unrooted, (∏ e ∈ b.val, G.network.weight e) *
    ∏ c : G.Component b.val, (1 + ∑ x : G.Member b.val c, p x.val)

theorem pinned_partition (hp : ∀ x, p x ≠ ⊤) :
    (G.pinned p hp).network.partition = G.componentPartition p := by
  rw [Pin.sum_marks,tsum_fintype]
  simp only [Pin.choice_sum,componentPartition]

/-- The joint generating function of the full sampler, with the paper's
component expression for the denominator. -/
theorem joint_generating_function (o : Order V) (hp : ∀ x, p x ≠ ⊤) :
    (∑' r : G.network.Histories o, G.network.probability r.val *
      ∏ x, (G.network.D x / (G.network.D x + p x)) ^ number r.val x) =
      G.network.partition / G.componentPartition p := by
  rw [G.joint_transform o p hp,G.pinned_partition p hp]

set_option pp.fullNames true
#print axioms Forest.Multigraph.pinned_partition
#print axioms Forest.Multigraph.joint_generating_function

end
end Forest.Multigraph
