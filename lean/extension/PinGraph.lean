import Multigraph

/-! Adjoin one boundary vertex and one labelled edge from each old vertex to it.
The cycles avoiding the boundary are exactly the old cycles, including flags. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network Pieces
open scoped ENNReal

variable {V E : Type} (G : Multigraph V E) (p : V → ℝ≥0∞) (hp : ∀ x, p x ≠ ⊤)

def pinned : Multigraph (Option V) (E ⊕ V) where
  ends := Sum.elim (fun e => (some (G.ends e).1, some (G.ends e).2)) (fun x => (some x, none))
  distinct := by
    rintro (e|x)
    · exact fun h => G.distinct e (Option.some.inj h)
    · simp
  weight := Sum.elim G.weight p
  finite := by
    rintro (e|x)
    · exact G.finite e
    · exact hp x

namespace Pin
@[simp] theorem old (x : V) (e : E) :
    (G.pinned p hp).network.other (some x) (.inl e) = (G.network.other x e).map some := by
  simp only [network,pinned,Sum.elim_inl,Option.some.injEq]
  split <;> simp

@[simp] theorem newEdge (x y : V) :
    (G.pinned p hp).network.other (some x) (.inr y) =
      if x = y then some none else none := by
  simp [network,pinned]

@[simp] theorem oldWeight (e : E) :
    (G.pinned p hp).network.weight (.inl e) = G.network.weight e := rfl

@[simp] theorem pinWeight (x : V) :
    (G.pinned p hp).network.weight (.inr x) = p x := rfl

theorem rate [Fintype V] [Fintype E] (x : V) :
    (G.pinned p hp).network.D (some x) = G.network.D x + p x := by
  unfold Network.D
  rw [Fintype.sum_sum_type,add_assoc]
  have term (y : V) :
      (if (G.pinned p hp).network.other (some x) (.inr y) ≠ none then
        (G.pinned p hp).network.weight (.inr y) else 0) = if x = y then p y else 0 := by
    by_cases h : x = y <;> simp [h]
  simp only [term,old,oldWeight]
  simp

def liftAction (a : V → Option E) : Option V → Option (E ⊕ V)
  | none => none
  | some x => (a x).map Sum.inl

theorem follow (a : V → Option E) (x : V) :
    (G.pinned p hp).network.follow (liftAction a) (some x) =
      some (G.network.follow a x) := by
  cases h : a x with
  | none => simp [Network.follow,liftAction,h]
  | some e =>
    cases k : G.network.other x e <;> simp [Network.follow,liftAction,h,k]

theorem orbit (a : V → Option E) (x : V) (n : Nat) :
    ((G.pinned p hp).network.follow (liftAction a))^[n] (some x) =
      some ((G.network.follow a)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,follow,Function.iterate_succ_apply']

theorem hit (a : V → Option E) (x : V) :
    liftAction a (some x) ≠ none ↔ a x ≠ none := by simp [liftAction]

def liftCycle (c : G.network.Cycle) : (G.pinned p hp).network.Cycle where
  action := liftAction c.action
  flag := c.flag.map Sum.inl
  valid := by
    rintro (_|x) j h
    · cases h
    obtain ⟨e,act,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y,k⟩ := c.valid x e act
    exact ⟨some y,by simp [k]⟩
  live := by
    obtain ⟨x,h⟩ := c.live
    exact ⟨some x,(hit ..).mpr h⟩
  closed := by
    rintro (_|x) h
    · exact (h rfl).elim
    rw [follow,hit]
    exact c.closed _ ((hit ..).mp h)
  around := by
    rintro (_|x) (_|y) hx hy
    · exact (hx rfl).elim
    · exact (hx rfl).elim
    · exact (hy rfl).elim
    obtain ⟨n,eq⟩ := c.around x y ((hit ..).mp hx) ((hit ..).mp hy)
    exact ⟨n,by rw [orbit,eq]⟩
  single := by
    intro j h
    obtain ⟨e,flag,rfl⟩ := Option.map_eq_some_iff.mp h
    rintro (_|x) hx
    · exact (hx rfl).elim
    simp [liftAction,c.single _ flag x ((hit ..).mp hx)]

theorem lift_injective : Function.Injective (liftCycle G p hp) := by
  intro c d eq
  apply Cycle.ext
  · funext x
    exact Option.map_injective Sum.inl_injective
      (congrArg (fun z => z.action (some x)) eq)
  · exact Option.map_injective Sum.inl_injective (congrArg Cycle.flag eq)

theorem lift_range (d : (G.pinned p hp).network.Cycle) (miss : d.action none = none) :
    ∃ c, liftCycle G p hp c = d := by
  have noPin (x y : V) (h : d.action (some x) = some (.inr y)) : False := by
    have edge := d.valid.edge h
    rw [newEdge] at edge
    split at edge
    · exact d.closed _ (by simp [h]) ((Option.some.inj edge).symm ▸ miss)
    · contradiction
  let a : V → Option E := fun x => (d.action (some x)).bind Sum.getLeft?
  have act : d.action = liftAction a := by
    funext v
    cases v with
    | none => exact miss
    | some x =>
      cases h : d.action (some x) with
      | none => simp [a,liftAction,h]
      | some j =>
        cases j with
        | inl e => simp [a,liftAction,h]
        | inr y => exact (noPin x y h).elim
  have flag : d.flag = (d.flag.bind Sum.getLeft?).map Sum.inl := by
    cases hf : d.flag with
    | none => rfl
    | some j =>
      cases j with
      | inl e => rfl
      | inr y =>
        obtain ⟨_|x,h⟩ := d.live
        · exact (h miss).elim
        · exact (noPin _ _ (d.single _ hf _ h)).elim
  have hits (x : V) : d.action (some x) ≠ none ↔ a x ≠ none := by rw [act,hit]
  let c : G.network.Cycle := {
    action := a
    flag := d.flag.bind Sum.getLeft?
    valid := by
      intro x e lab
      obtain ⟨z,hz⟩ := d.valid (some x) (.inl e) (by simp [act,liftAction,lab])
      rw [old] at hz
      obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp hz
      exact ⟨y,hy⟩
    live := by
      obtain ⟨_|x,h⟩ := d.live
      · exact (h miss).elim
      exact ⟨x,(hits _).mp h⟩
    closed := by
      intro x hx
      have h := d.closed _ ((hits x).mpr hx)
      rw [act,follow,hit] at h
      exact h
    around := by
      intro x y hx hy
      obtain ⟨n,h⟩ := d.around _ _ ((hits x).mpr hx) ((hits y).mpr hy)
      rw [act,orbit] at h
      exact ⟨n,Option.some.inj h⟩
    single := by
      intro e he x hx
      have f : d.flag = some (.inl e) := flag.trans (by rw [he]; rfl)
      have lab := d.single _ f _ ((hits x).mpr hx)
      simp [a,lab] }
  exact ⟨c,Cycle.ext act.symm flag.symm⟩

end Pin
end
end Forest.Multigraph
