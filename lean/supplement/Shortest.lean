import Branches

/-! Orient every undirected forest toward the smallest vertex of each
component. A shortest-route construction works first on arbitrary edge
sets. Acyclicity is needed only to prove that no edge is omitted. -/
namespace Forest.Network
noncomputable section
open Classical
open scoped ENNReal
open Pieces Pieces.Turns
variable {V E : Type} [Fintype V] {N : Network V E} {s : Finset E}
    {x y : V} {rank : V → Nat}

theorem minimum (N : Network V E) (s : Finset E) (rank : V → Nat) (x : V) :
    ∃ r, N.Linked s x r ∧ ∀ z, N.Linked s x z → rank r ≤ rank z := by
  let c := Finset.univ.filter (N.Linked s x)
  obtain ⟨r,h,m⟩ := Finset.exists_min_image c rank
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl ..⟩⟩
  exact ⟨r,(Finset.mem_filter.mp h).2,fun z hz =>
    m z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩

def dest (N : Network V E) (s : Finset E) (rank : V → Nat) (x : V) :=
  (N.minimum s rank x).choose

theorem reach_dest (N : Network V E) (s : Finset E) (rank : V → Nat) (x : V) :
    N.Linked s x (N.dest s rank x) := (N.minimum s rank x).choose_spec.1

theorem dest_eq (U : N.Undirected) (inj : Function.Injective rank)
    (link : N.Linked s x y) : N.dest s rank x = N.dest s rank y := by
  apply inj
  exact Nat.le_antisymm
    ((N.minimum s rank x).choose_spec.2 _ (link.trans (N.reach_dest s rank y)))
    ((N.minimum s rank y).choose_spec.2 _ ((link.symm U).trans (N.reach_dest s rank x)))

def dist (N : Network V E) (s : Finset E) (rank : V → Nat) (x : V) :=
  Nat.find (N.reach_dest s rank x)

def Near (N : Network V E) (s : Finset E) (rank : V → Nat) (x : V) (a : Option E) :=
  (a = none → x = N.dest s rank x) ∧ ∀ e, a = some e →
    e ∈ s ∧ ∃ y, N.other x e = some y ∧ N.dist s rank y < N.dist s rank x

theorem near_exists (U : N.Undirected) (inj : Function.Injective rank)
    (s : Finset E) (x : V) : ∃ a, N.Near s rank x a := by
  have step : N.Route s x (N.dest s rank x) (N.dist s rank x) :=
    Nat.find_spec (N.reach_dest s rank x)
  generalize he : N.dest s rank x = r at step
  generalize hn : N.dist s rank x = n at step
  cases step with
  | nil => exact ⟨none,fun _ => he.symm,by simp⟩
  | @cons _ y _ n e mem xy tail =>
    refine ⟨some e,by simp,?_⟩
    intro j eq
    cases eq
    refine ⟨mem,y,xy,?_⟩
    have d := dest_eq U inj (Linked.edge mem xy)
    have path : N.Route s y (N.dest s rank y) n := by rwa [← d,he]
    rw [hn]
    exact Nat.lt_succ_of_le (Nat.find_min' _ path)

theorem spanning (U : N.Undirected) (inj : Function.Injective rank) (s : Finset E) :
    ∃ a, N.Rooted rank a ∧ (∀ x e, a x = some e → e ∈ s) ∧
      ∀ x, Visits (N.follow a) x (N.dest s rank x) := by
  choose a ha using near_exists U inj s
  have reach (x : V) :
      Visits (N.follow a) x (N.dest s rank x) ∧ a (N.dest s rank x) = none := by
    induction hn : N.dist s rank x using Nat.strongRecOn generalizing x with
    | ind n ih =>
      cases lab : a x with
      | none =>
        have fixed := (ha x).1 lab
        rw [← fixed]
        exact ⟨.self ..,lab⟩
      | some e =>
        obtain ⟨mem,y,xy,small⟩ := (ha x).2 e lab
        have dst := dest_eq U inj (Linked.edge mem xy)
        obtain ⟨toY,stop⟩ := ih _ (small.trans_eq hn) y rfl
        have first : Visits (N.follow a) x y := ⟨1,by simp [follow,lab,xy]⟩
        rw [dst]
        exact ⟨first.then_visit toY,stop⟩
  refine ⟨a,⟨?_,?_⟩,fun x e lab => ((ha x).2 e lab).1,fun x => (reach x).1⟩
  · intro x e lab
    obtain ⟨_,y,h,_⟩ := (ha x).2 e lab
    exact ⟨y,h⟩
  · intro x
    exact ⟨_,(reach x).1,(reach x).2,(N.minimum s rank x).choose_spec.2 _ (.refl ..)⟩

variable [Fintype E]

theorem orient_exists (U : N.Undirected) (inj : Function.Injective rank) (h : N.Acyclic s) :
    ∃ a, N.Rooted rank a ∧ labels a = s := by
  obtain ⟨a,rooted,sub,reach⟩ := spanning U inj s
  refine ⟨a,rooted,Finset.ext (fun j => ?_)⟩
  rw [label_mem]
  constructor
  · rintro ⟨v,hv⟩; exact sub v j hv
  · intro mem
    by_contra absent
    have safe (v : V) (k : E) (lab : a v = some k) : k ∈ s.erase j := by
      refine Finset.mem_erase.mpr ⟨?_,sub v k lab⟩
      rintro rfl
      exact absent ⟨v,lab⟩
    obtain ⟨x,y,xy⟩ := U.exists_pair j
    have d := dest_eq U inj (Linked.edge mem xy)
    have path := visited_link rooted.legal safe (reach x)
    rw [d] at path
    exact h j mem x y xy (path.trans ((visited_link rooted.legal safe (reach y)).symm U))

namespace Undirected
variable (U : N.Undirected) (inj : Function.Injective rank)
include U inj

def orient (b : N.Unrooted) : V → Option E :=
  (orient_exists U inj b.property).choose

theorem rooted (b : N.Unrooted) : N.Rooted rank (U.orient inj b) :=
  (orient_exists U inj b.property).choose_spec.1

theorem recover (b : N.Unrooted) : labels (U.orient inj b) = b.val :=
  (orient_exists U inj b.property).choose_spec.2

theorem edge_weight (b : N.Unrooted) :
    Letters.treeWeight (U.orient inj b) N.weight = ∏ e ∈ b.val, N.weight e := by
  rw [(U.rooted inj b).weight U, U.recover inj b]

theorem root_min (b : N.Unrooted) (r : V) (small : ∀ v, rank r ≤ rank v) :
    U.orient inj b r = none := by
  let h := U.rooted inj b
  obtain ⟨y,_,stop,le⟩ := h.root r
  have eq := inj (Nat.le_antisymm le (small y))
  rwa [← eq]

end Undirected
end
end Forest.Network
