import Theorems

/-! A labelled undirected edge has exactly one unordered pair of
endpoints. Distinct labels may have the same endpoints. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E : Type} {N : Network V E} {s : Finset E}
    {x y z : V} {e : E}

structure Undirected (N : Network V E) : Prop where
  exists_pair : ∀ e, ∃ x y, N.other x e = some y
  reverse : ∀ x e y, N.other x e = some y → N.other y e = some x
  unique : ∀ x e y, N.other x e = some y → ∀ u v, N.other u e = some v →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- A finite walk from x to y using precisely n steps in s. -/
inductive Route (N : Network V E) (s : Finset E) : V → V → Nat → Prop
  | nil (x : V) : Route N s x x 0
  | cons {x y z : V} {n : Nat} {e : E} :
      e ∈ s → N.other x e = some y → Route N s y z n → Route N s x z (n+1)

def Linked (N : Network V E) (s : Finset E) (x y : V) := ∃ n, N.Route s x y n

theorem Route.append {i j : Nat} (a : N.Route s x y i) (b : N.Route s y z j) :
    N.Route s x z (j+i) := by
  induction a with
  | nil => exact b
  | cons h e _ ih => exact .cons h e (ih b)

namespace Linked

theorem refl (N : Network V E) (s : Finset E) (x : V) : N.Linked s x x :=
  ⟨0,.nil _⟩

theorem edge (h : e ∈ s) (a : N.other x e = some y) : N.Linked s x y :=
  ⟨1,.cons h a (.nil _)⟩

theorem trans (a : N.Linked s x y) (b : N.Linked s y z) : N.Linked s x z := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨j+i,u.append v⟩

theorem symm (a : N.Linked s x y) (U : N.Undirected) : N.Linked s y x := by
  obtain ⟨n,h⟩ := a
  induction h with
  | nil => exact .refl ..
  | cons h e _ ih => exact ih.trans (.edge h (U.reverse _ _ _ e))

theorem closed {T : V → Prop} (a : N.Linked s x y) (start : T x)
    (step : ∀ u v j, j ∈ s → N.other u j = some v → T u → T v) : T y := by
  obtain ⟨n,h⟩ := a
  induction h with
  | nil => exact start
  | cons h e _ ih => exact ih (step _ _ _ h e start)

end Linked

/-- An edge set is acyclic if removing any of its edges separates that
edge's endpoints. Parallel pairs therefore count as cycles. -/
def Acyclic (N : Network V E) (s : Finset E) :=
  ∀ e ∈ s, ∀ x y, N.other x e = some y → ¬ N.Linked (s.erase e) x y

abbrev Unrooted (N : Network V E) := {s : Finset E // N.Acyclic s}

/-- A label assignment gives one outgoing instruction at each vertex.
The total function uses the vertex itself for a stop. -/
def follow (N : Network V E) (a : V → Option E) (x : V) :=
  match a x with
  | none => x
  | some e => (N.other x e).getD x

def Legal (N : Network V E) (a : V → Option E) :=
  ∀ v e, a v = some e → ∃ t, N.other v e = some t

variable {a : V → Option E}

theorem Legal.edge (h : N.Legal a) (lab : a x = some e) :
    N.other x e = some (N.follow a x) := by
  obtain ⟨y,hxy⟩ := h x e lab
  simp [follow,lab,hxy]

theorem Legal.stop (h : N.Legal a) (x : V) : N.follow a x = x ↔ a x = none := by
  constructor
  · intro eq
    cases lab : a x with
    | none => rfl
    | some e => exact (N.loopless _ _ ((h.edge lab).trans (congrArg some eq))).elim
  · intro eq; simp [follow,eq]

theorem Legal.go (h : N.Legal a) (ne : N.follow a x ≠ x) :
    ∃ e, a x = some e ∧ N.other x e = some (N.follow a x) := by
  cases lab : a x with
  | none => exact (ne ((h.stop x).mpr lab)).elim
  | some e => exact ⟨e,rfl,h.edge lab⟩

theorem Legal.move {w : Tape V E} (h : N.Chain x w y) (fit : Fits a w) :
    Steps (N.follow a) x (w.map Prod.fst) y := by
  induction h with
  | nil => exact .nil _
  | @cons s t z e w inc _ ih =>
    have label : a s = some e := fit (s,some e) (by simp)
    have go : N.follow a s = t := by simp [follow,label,inc]
    apply Steps.cons
    rw [go]
    exact ih (fun v hv => fit _ (List.mem_cons_of_mem _ hv))

/-- The arrow map has terminating orbits and the terminal point is
the least vertex visited from each start. -/
structure Rooted (N : Network V E) (rank : V → Nat) (a : V → Option E) : Prop where
  legal : N.Legal a
  root : ∀ x, ∃ y, Visits (N.follow a) x y ∧ a y = none ∧ rank y ≤ rank x

namespace Rooted
variable {rank : V → Nat} (h : N.Rooted rank a)

include h

theorem eventual (x : V) : ∃ n : Nat, a ((N.follow a)^[n] x) = none := by
  obtain ⟨y,⟨n,rfl⟩,stop,_⟩ := h.root x
  exact ⟨n,stop⟩

def height (x : V) : Nat := Nat.find (h.eventual x)

theorem descends (x : V) (ne : N.follow a x ≠ x) :
    h.height (N.follow a x) < h.height x := by
  have spec : a ((N.follow a)^[h.height x] x) = none := Nat.find_spec (h.eventual x)
  cases eq : h.height x with
  | zero =>
    rw [eq] at spec
    exact (ne ((h.legal.stop x).mpr spec)).elim
  | succ n =>
    rw [eq,Function.iterate_succ_apply] at spec
    exact Nat.lt_succ_of_le (Nat.find_min' _ spec)

def map : ForestMap V := ⟨N.follow a,h.height,h.descends⟩

theorem parents : N.ParentEdges h.map a :=
  fun x => ⟨(h.legal.stop x).mp,h.legal.go⟩

theorem least (path : Visits (N.follow a) x y) (fixed : N.follow a y = y) :
    rank y ≤ rank x := by
  obtain ⟨z,toZ,stopZ,hz⟩ := h.root x
  have fz := (h.legal.stop z).mpr stopZ
  rcases path.comparable toZ with g|g
  · have eq : z = y := g.closed (T:=fun v => v = y) rfl (by intro v ev; rwa [ev])
    rwa [← eq]
  · have eq : y = z := g.closed (T:=fun v => v = z) rfl (by intro v ev; rwa [ev])
    rwa [eq]

end Rooted
end
end Forest.Network
