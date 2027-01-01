import CycleModel

/-! Recover the erasure label from the raw cycle word. Assemble the
catalogues from the graph and any enumeration of its vertices. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E : Type} {N : Network V E} {ss : List V} {s : V}

namespace Undirected
variable {U : N.Undirected} {c : N.Cycle} {w : Tape V E}

theorem describe (h : Chunk U.letters c w) :
    (∀ v, v ∈ w.map Prod.fst ↔ c.action v ≠ none) ∧
    ((c.flag = none ∧ (∀ v, (v,none) ∉ w) ∧ spelled c.action (w.map Prod.fst) = w) ∨
     (∃ e y z, c.flag = some e ∧ w = [(y,some e),(z,none)])) := by
  obtain ⟨y,t,nd,loop,supp,rfl⟩ := h
  have sites : (U.letters.cycle c y t).map Prod.fst = y::t :=
    (U.letters.spelling (fun _ => none)).tails c y t
  rw [sites]
  refine ⟨supp,?_⟩
  cases flag : c.flag with
  | none =>
    refine .inl ⟨rfl,?_,(U.ordinary_word c flag y t (fun v => (supp v).mp)).symm⟩
    intro v
    simp [Letters.cycle,letters,flag]
  | some e =>
    obtain ⟨_,word⟩ := U.letters.dimer (c:=c) (y:=y) (e:=e) flag
      ((supp y).mp (by simp)) nd loop
    exact .inr ⟨e,y,_,rfl,word⟩

theorem names (U : N.Undirected) : Named U.letters := by
  intro c d w hc hd
  obtain ⟨sc,ec⟩ := describe hc
  obtain ⟨sd,ed⟩ := describe hd
  have missing (v) (m : v ∉ w.map Prod.fst) : c.action v = d.action v := by
    have a : c.action v = none := by by_contra h; exact m ((sc v).mpr h)
    have b : d.action v = none := by by_contra h; exact m ((sd v).mpr h)
    exact a.trans b.symm
  rcases ec with ⟨fc,plain,cword⟩ | ⟨e,y,z,fc,cword⟩ <;>
    rcases ed with ⟨fd,plain',dword⟩ | ⟨j,r,t,fd,dword⟩
  · apply Cycle.ext _ (fc.trans fd.symm)
    funext v
    by_cases m : v ∈ w.map Prod.fst
    · exact labels_of_eq (cword.trans dword.symm) v m
    · exact missing v m
  · exact (plain t (by simp [dword])).elim
  · exact (plain' z (by simp [cword])).elim
  · have ee : e = j := by
      have h := cword.symm.trans dword
      exact Option.some.inj (Prod.mk.inj (List.cons.inj h).1).2
    subst j
    apply Cycle.ext _ (fc.trans fd.symm)
    funext v
    by_cases m : v ∈ w.map Prod.fst
    · exact (c.single _ fc v ((sc v).mp m)).trans (d.single _ fd v ((sd v).mp m)).symm
    · exact missing v m

end Undirected

/-- An order is just a duplicate-free list containing every vertex. -/
structure Order (V : Type) where
  vertices : List V
  complete : ∀ v, v ∈ vertices
  once : vertices.Nodup

namespace Order

def rank (o : Order V) (x : V) := o.vertices.idxOf x

theorem inj (o : Order V) : Function.Injective o.rank :=
  fun x _ e => (List.idxOf_inj (o.complete x)).mp e

theorem index_increasing (nd : ss.Nodup) :
    ss.Pairwise (fun i j => ss.idxOf i < ss.idxOf j) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have ne (v) (hv : v ∈ ss) : s ≠ v := fun eq => absent (eq.symm ▸ hv)
    apply List.pairwise_cons.mpr
    constructor
    · intro v hv; rw [List.idxOf_cons_self,List.idxOf_cons_ne ss (ne v hv)];omega
    · apply (ih tail).imp_of_mem
      intro x y hx hy lt
      rw [List.idxOf_cons_ne ss (ne x hx),List.idxOf_cons_ne ss (ne y hy)]
      exact Nat.succ_lt_succ lt

theorem increasing (o : Order V) : o.vertices.Pairwise (fun i j => o.rank i < o.rank j) :=
  index_increasing o.once

def first (o : Order V) (v : V) : Order V where
  vertices := v :: o.vertices.erase v
  complete x := by
    by_cases h : x = v
    · simp [h]
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h).mpr (o.complete _))
  once := List.nodup_cons.mpr ⟨o.once.not_mem_erase,o.once.erase v⟩

theorem first_rank (o : Order V) (v : V) : (o.first v).rank v = 0 :=
  List.idxOf_cons_self

def defaultOrder (V : Type) [Fintype V] : Order V :=
  ⟨Finset.univ.toList,by simp,Finset.nodup_toList _⟩

end Order

namespace Undirected
variable [Fintype V] [Fintype E] (U : N.Undirected) (o : Order V)

def parent := U.orient o.inj

def roots (b : N.Unrooted) := (U.rooted o.inj b).map

/-- The empty finished set and the first vertex alone satisfy prior. -/
def catalogue (D : V → Prop) (prior : ∀ x, D x → ∀ v, o.rank x ≤ o.rank v) :
    N.Catalogue U.letters (U.roots o) (U.parent o) o.vertices D where
  rank := o.rank
  all := o.complete
  once := o.once
  edges b := (U.rooted o.inj b).parents
  orientation b := by
    let h := U.rooted o.inj b
    refine ⟨o.increasing,fun _ _ path fixed => h.least path fixed,fun v _ => o.complete v,?_⟩
    intro x hx
    have eq := (h.legal.stop x).mpr (U.root_min o.inj b x (prior x hx))
    change D (N.follow (U.orient o.inj b) x)
    rwa [eq]
  distinct := by
    intro b b' equal
    have eq : U.parent o b = U.parent o b' := by
      funext v
      by_cases d : D v
      · exact (U.root_min o.inj b _ (prior v d)).trans (U.root_min o.inj b' _ (prior v d)).symm
      · exact equal v d
    apply Subtype.ext
    exact (U.recover o.inj b).symm.trans
      ((congrArg labels eq).trans (U.recover o.inj b'))
  forests := all_forests U o.inj o.complete o.increasing prior
  arrows := U.cycle_edges
  unique := U.names
  pieces := U.all_pieces

def full := U.catalogue o (fun _ => False) (fun _ h => h.elim)
def skipped (v : V) := U.catalogue (o.first v) (fun x => x = v) (by
  intro x hx y
  subst x
  rw [o.first_rank]
  exact Nat.zero_le _)

theorem reorient (o' : Order V) (b : N.Unrooted) :
    Letters.treeWeight (U.parent o' b) N.weight = Letters.treeWeight (U.parent o b) N.weight :=
  (U.edge_weight o'.inj b).trans (U.edge_weight o.inj b).symm

end Undirected
end
end Forest.Network
