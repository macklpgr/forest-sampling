import PinGraph

/-! Deleting the boundary and its incident labels leaves a forest with at
most one marked vertex in each component. Prove both directions directly
from the edge-deletion definition of acyclicity. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network
open scoped ENNReal

variable {V E : Type} (G : Multigraph V E) (p : V → ℝ≥0∞) (hp : ∀ x, p x ≠ ⊤)
  {s : Finset E} {t : Finset V} {x y : V}

def Separated (s : Finset E) (t : Finset V) :=
  ∀ x ∈ t, ∀ y ∈ t, G.network.Linked s x y → x = y

namespace Pin

theorem mono_link {s' : Finset E} (sub : s ⊆ s') (h : G.network.Linked s x y) :
    G.network.Linked s' x y :=
  h.closed (T := G.network.Linked s' x) (.refl ..)
    (fun _ _ _ he edge hx => hx.trans (.edge (sub he) edge))

theorem lift_link (t : Finset V) (h : G.network.Linked s x y) :
    (G.pinned p hp).network.Linked (s.disjSum t) (some x) (some y) :=
  h.closed (T := fun v => (G.pinned p hp).network.Linked (s.disjSum t) (some x) (some v))
    (.refl ..) (fun _ _ e he edge hx =>
      hx.trans (.edge (Finset.inl_mem_disjSum.mpr he) (by simp [edge])))

/-- A path starting in a component without a pin stays inside it. -/
theorem confined (free : ∀ u ∈ t, ¬ G.network.Linked s x u) {z : Option V}
    (h : (G.pinned p hp).network.Linked (s.disjSum t) (some x) z) :
    ∃ y, z = some y ∧ G.network.Linked s x y := by
  apply h.closed (T := fun v => ∃ y, v = some y ∧ G.network.Linked s x y)
    ⟨x,rfl,.refl ..⟩
  rintro _ v (e|u) he edge ⟨a,rfl,ha⟩
  · rw [old] at edge
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp edge
    exact ⟨b,rfl,ha.trans (.edge (Finset.inl_mem_disjSum.mp he) hb)⟩
  · rw [newEdge] at edge
    split at edge
    · rename_i eq
      subst u
      exact (free _ (Finset.inr_mem_disjSum.mp he) ha).elim
    · contradiction

theorem erase_left [DecidableEq (E ⊕ V)] (s : Finset E) (t : Finset V) (e : E) :
    (s.disjSum t).erase (.inl e) = (s.erase e).disjSum t := by
  ext j
  cases j <;> simp

theorem erase_right [DecidableEq (E ⊕ V)] (s : Finset E) (t : Finset V) (x : V) :
    (s.disjSum t).erase (.inr x) = s.disjSum (t.erase x) := by
  ext j
  cases j <;> simp

theorem endpoints {A B : Type} (L : Multigraph A B) (f : Finset B) :
    L.network.Acyclic f ↔
      ∀ e ∈ f, ¬ L.network.Linked (f.erase e) (L.ends e).1 (L.ends e).2 := by
  refine ⟨fun h e he => h e he _ _ ((L.incidence ..).mpr (.inl ⟨rfl,rfl⟩)),?_⟩
  intro h e he a b inc link
  rcases (L.incidence ..).mp inc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h e he link
  · exact h e he (link.symm L.undirected)

theorem no_bypass (ac : G.network.Acyclic s) (sep : G.Separated s t)
    {e : E} (he : e ∈ s) (edge : G.network.other x e = some y) :
    ¬ (G.pinned p hp).network.Linked ((s.erase e).disjSum t) (some x) (some y) := by
  intro h
  have both (a b : V) (path : (G.pinned p hp).network.Linked
      ((s.erase e).disjSum t) (some a) (some b))
      (cut : ¬ G.network.Linked (s.erase e) a b) :
      ∃ u ∈ t, G.network.Linked (s.erase e) a u := by
    by_contra! free
    obtain ⟨z,eq,hz⟩ := confined G p hp free path
    cases eq
    exact cut hz
  have cut := ac e he x y edge
  obtain ⟨u,hu,xu⟩ := both x y h cut
  obtain ⟨v,hv,yv⟩ := both y x (h.symm (G.pinned p hp).undirected)
    (fun k => cut (k.symm G.undirected))
  have sub := Finset.erase_subset e s
  have eq := sep u hu v hv (((mono_link G sub xu).symm G.undirected).trans
    ((Linked.edge he edge).trans (mono_link G sub yv)))
  subst v
  exact cut (xu.trans (yv.symm G.undirected))

theorem acyclic_iff (s : Finset E) (t : Finset V) :
    (G.pinned p hp).network.Acyclic (s.disjSum t) ↔
      G.network.Acyclic s ∧ G.Separated s t := by
  constructor
  · intro ac
    constructor
    · intro e he a b step h
      apply ac (.inl e) (Finset.inl_mem_disjSum.mpr he) (some a) (some b) (by simp [step])
      rw [@erase_left V E (fun _ _ => Classical.propDecidable _)]
      exact lift_link G p hp _ h
    · intro a ha b hb link
      by_contra ne
      apply ac (.inr a) (Finset.inr_mem_disjSum.mpr ha) (some a) none (by simp)
      rw [@erase_right V E (fun _ _ => Classical.propDecidable _)]
      exact (lift_link G p hp _ link).trans
        (.edge (Finset.inr_mem_disjSum.mpr (Finset.mem_erase.mpr ⟨Ne.symm ne,hb⟩)) (by simp))
  · rintro ⟨ac,sep⟩
    apply (endpoints _ _).mpr
    rintro (e|a) he
    · rw [@erase_left V E (fun _ _ => Classical.propDecidable _)]
      exact no_bypass G p hp ac sep (Finset.inl_mem_disjSum.mp he)
        ((G.incidence ..).mpr (.inl ⟨rfl,rfl⟩))
    · rw [@erase_right V E (fun _ _ => Classical.propDecidable _)]
      have free : ∀ u ∈ t.erase a, ¬ G.network.Linked s a u := by
        intro u hu link
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
        exact ne (sep _ (Finset.inr_mem_disjSum.mp he) _ mem link).symm
      intro link
      obtain ⟨_,eq,_⟩ := confined G p hp free (z := none) link
      contradiction

abbrev Marks (s : Finset E) := {t : Finset V // G.Separated s t}

def forestEquiv :
    (Σ b : G.network.Unrooted, Marks G b.val) ≃ (G.pinned p hp).network.Unrooted where
  toFun z := ⟨z.1.val.disjSum z.2.val, (acyclic_iff G p hp _ _).mpr ⟨z.1.property,z.2.property⟩⟩
  invFun b :=
    let h := (acyclic_iff G p hp b.val.toLeft b.val.toRight).mp
      (by rw [Finset.toLeft_disjSum_toRight]; exact b.property)
    ⟨⟨b.val.toLeft,h.1⟩,⟨b.val.toRight,h.2⟩⟩
  left_inv := by
    rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    have ext (a b : Σ f : G.network.Unrooted, Marks G f.val)
        (h : a.1.val = b.1.val) (k : a.2.val = b.2.val) : a = b := by
      obtain ⟨⟨u,hu⟩,⟨r,hr⟩⟩ := a
      obtain ⟨⟨v,hv⟩,⟨l,hl⟩⟩ := b
      cases h
      cases k
      rfl
    exact ext _ _ Finset.toLeft_disjSum Finset.toRight_disjSum
  right_inv b := Subtype.ext Finset.toLeft_disjSum_toRight

theorem sum_marks [Fintype V] [Fintype E] :
    (G.pinned p hp).network.partition =
    ∑' b : G.network.Unrooted, (∏ e ∈ b.val, G.network.weight e) *
      ∑' t : Marks G b.val, ∏ x ∈ t.val, p x := by
  unfold Network.partition
  rw [← (forestEquiv G p hp).tsum_eq,tsum_sigma']
  apply tsum_congr
  intro b
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro t
  exact Finset.prod_disjSum b.val t.val (G.pinned p hp).network.weight

end Pin
end
end Forest.Multigraph
