import GraphCost

/-! Direct input format: one pair of distinct endpoints and one finite
nonnegative weight for each edge label. Repeated endpoint pairs are allowed. -/
namespace Forest
noncomputable section
open Classical
open scoped ENNReal
variable {V E : Type}

structure Multigraph (V E : Type) where
  ends : E → V × V
  distinct : ∀ e, (ends e).1 ≠ (ends e).2
  weight : E → ℝ≥0∞
  finite : ∀ e, weight e ≠ ⊤

namespace Multigraph

def unit (ends : E → V × V) (distinct : ∀ e, (ends e).1 ≠ (ends e).2) : Multigraph V E :=
  ⟨ends,distinct,fun _ => 1,by simp⟩

variable (G : Multigraph V E)

def network : Network V E where
  other x e :=
    if x = (G.ends e).1 then some (G.ends e).2
    else if x = (G.ends e).2 then some (G.ends e).1 else none
  loopless := by
    intro x e
    by_cases h : x = (G.ends e).1
    · subst x; simp [Ne.symm (G.distinct e)]
    by_cases k : x = (G.ends e).2
    · subst x; simp [Ne.symm (G.distinct e),G.distinct e]
    · simp [h,k]
  weight := G.weight
  finite := G.finite

theorem incidence (x y : V) (e : E) :
    G.network.other x e = some y ↔
      (x = (G.ends e).1 ∧ y = (G.ends e).2) ∨ (x = (G.ends e).2 ∧ y = (G.ends e).1) := by
  by_cases a : x = (G.ends e).1
  · subst x; simp [network,G.distinct e,eq_comm]
  by_cases b : x = (G.ends e).2
  · subst x; simp [network,Ne.symm (G.distinct e),eq_comm]
  · simp [network,a,b]

theorem undirected : G.network.Undirected := by
  constructor
  · intro e; exact ⟨(G.ends e).1,(G.ends e).2,(G.incidence ..).mpr (.inl ⟨rfl,rfl⟩)⟩
  · intro x e y h
    rw [G.incidence] at h ⊢
    exact h.elim (fun a => .inr a.symm) (fun a => .inl a.symm)
  · intro x e y h u v k
    rw [G.incidence] at h k
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end Multigraph

namespace Network
variable [Fintype V] [Fintype E] {N : Network V E}

omit [Fintype V] in
theorem partition_finite (N : Network V E) : N.partition ≠ ⊤ := by
  unfold partition
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro b _
  have aux (s : Finset E) : (∏ e ∈ s, N.weight e) ≠ ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s ne ih =>
      rw [Finset.prod_insert ne]
      exact ENNReal.mul_ne_top (N.finite e) ih
  exact aux b.val

omit [Fintype V] in
theorem partition_pos (N : Network V E) : 1 ≤ N.partition := by
  let b : N.Unrooted := ⟨∅,by intro j hj; simp at hj⟩
  unfold partition
  rw [tsum_fintype]
  have h := Finset.single_le_sum (f:=fun a : N.Unrooted => ∏ e ∈ a.val, N.weight e)
    (fun _ _ => by simp) (Finset.mem_univ b)
  simpa [b] using h

/-- Uniform probability for each unrooted acyclic edge set. -/
theorem Undirected.uniform (U : N.Undirected) (o : Order V)
    (one : ∀ e, N.weight e = 1) (b : N.Unrooted) :
    (∑' r : N.Histories o, if N.out o r.val = b.val then N.probability r.val else 0) =
      1 / (Fintype.card N.Unrooted : ℝ≥0∞) := by
  rw [U.output o b.val,ite_eq_left b.property]
  simp [partition,one,tsum_fintype]

end Network
end
end Forest
