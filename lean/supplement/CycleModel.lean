import PlanOrder

/-! A cycle up to rotation is represented by its partial outgoing label
map. A separate flag distinguishes the edge/pop dimer from an ordinary
two-cycle on the same label. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E : Type} {N : Network V E}

structure Cycle (N : Network V E) where
  action : V → Option E
  flag : Option E
  valid : N.Legal action
  live : ∃ v, action v ≠ none
  closed : ∀ v, action v ≠ none → action (N.follow action v) ≠ none
  around : ∀ x y, action x ≠ none → action y ≠ none → Visits (N.follow action) x y
  single : ∀ e, flag = some e → ∀ v, action v ≠ none → action v = some e

namespace Cycle

theorem ext {c d : N.Cycle} (a : c.action = d.action) (f : c.flag = d.flag) : c = d := by
  cases c; cases d; simp_all

theorem hasLabel (c : N.Cycle) : ∃ j, ∃ v, c.action v = some j := by
  obtain ⟨v,h⟩ := c.live
  cases e : c.action v with
  | none => exact (h e).elim
  | some j => exact ⟨j,v,e⟩

def arrow (c : N.Cycle) (x : V) := (c.action x).getD c.hasLabel.choose

theorem at_site (c : N.Cycle) {x : V} (hx : c.action x ≠ none) :
    c.action x = some (c.arrow x) := by
  unfold arrow
  cases eq : c.action x with
  | none => exact (hx eq).elim
  | some => rfl

end Cycle

def pieces (N : Network V E) : Pieces V N.Cycle :=
  ⟨fun c v => c.action v ≠ none,fun c => c.live⟩

def turns (N : Network V E) : N.pieces.Turns :=
  ⟨fun c => N.follow c.action,fun c => c.closed,fun c => c.around⟩

namespace Undirected
variable (U : N.Undirected)

def letters : N.turns.Letters E where
  arrow := Cycle.arrow
  flagged := Cycle.flag
  flip := by
    intro c e flag v hit
    have lab := c.single e flag v hit
    have edge := c.valid.edge lab
    have rev := U.reverse _ _ _ edge
    have next := c.single e flag _ (c.closed v hit)
    exact ⟨fun eq => N.loopless _ _ (edge.trans (congrArg some eq)),
      Option.some.inj ((c.valid.edge next).symm.trans rev)⟩

theorem cycle_edges : N.CycleEdges U.letters := by
  intro c v hv
  change N.other v (c.flag.getD (c.arrow v)) = some (N.follow c.action v)
  cases eq : c.flag with
  | none => exact c.valid.edge (c.at_site hv)
  | some e => exact c.valid.edge (c.single e eq v hv)

theorem ordinary_word (c : N.Cycle) (flag : c.flag = none)
    (y : V) (t : List V) (hit : ∀ v ∈ y::t, c.action v ≠ none) :
    U.letters.cycle c y t = spelled c.action (y::t) := by
  simp only [Letters.cycle,letters,flag,spelled]
  apply List.map_inj_left.mpr
  intro v hv
  exact congrArg (Prod.mk v) (c.at_site (hit v hv)).symm

theorem ordinary_exists {y : V} {t : List V} {w : Tape V E}
    (chain : N.Chain y w y) (sites : w.map Prod.fst = y::t) (nd : (y::t).Nodup) :
    HasPiece U.letters y t w := by
  have fit := lookup_fits (sites.symm ▸ nd : (w.map Prod.fst).Nodup)
  have loop := Legal.move chain fit
  rw [sites] at loop
  have supp (v) : v ∈ y::t ↔ lookup w v ≠ none := by
    rw [← sites]
    refine ⟨?_,fun h => by by_contra absent; exact h (lookup_absent absent)⟩
    intro hv
    obtain ⟨⟨z,j⟩,m,eq⟩ := List.mem_map.mp hv
    change z = v at eq
    subst z
    obtain ⟨e,_,act,_⟩ := chain.labelled v j m
    have action : lookup w v = some e := (fit (v,j) m).trans act
    simp [action]
  let c : N.Cycle := {
    action := lookup w
    flag := none
    valid := by
      intro v e lab
      obtain ⟨j,z,h,edge⟩ := chain.labelled _ _ (lookup_mem lab)
      cases h; exact ⟨z,edge⟩
    live := ⟨y,(supp y).mp (by simp)⟩
    closed := fun v h => (supp _).mp (loop.trap (by simp) v ((supp v).mpr h))
    around := fun x z hx hz =>
      (loop.to_end ((supp x).mpr hx)).then_visit (loop.seen ((supp z).mpr hz))
    single := by simp }
  refine ⟨c,loop,supp,?_⟩
  rw [U.ordinary_word c rfl y t (fun v => (supp v).mp)]
  have restore := fit.spelled
  rwa [sites] at restore

theorem dimer_exists (y z : V) (e : E) (edge : N.other y e = some z) :
    HasPiece U.letters y [z] [(y,some e),(z,none)] := by
  have back := U.reverse _ _ _ edge
  let a := fun v => if v = y ∨ v = z then some e else none
  have ay : a y = some e := by simp [a]
  have az : a z = some e := by simp [a]
  have fy : N.follow a y = z := by simp [follow,ay,edge]
  have fz : N.follow a z = y := by simp [follow,az,back]
  have supp (v) : v ∈ [y,z] ↔ a v ≠ none := by by_cases h : v = y <;> simp [a,h]
  have loop : Steps (N.follow a) y [y,z] y := by
    apply Steps.cons; rw [fy]; apply Steps.cons; rw [fz]; exact .nil _
  let c : N.Cycle := {
    action := a
    flag := some e
    valid := by
      intro v j h
      unfold a at h
      split at h
      · rename_i hv
        cases h
        rcases hv with rfl|rfl
        · exact ⟨_,edge⟩
        · exact ⟨_,back⟩
      · contradiction
    live := ⟨y,(supp _).mp (by simp)⟩
    closed := fun v h => (supp _).mp (loop.trap (by simp) v ((supp _).mpr h))
    around := fun u v hu hv =>
      (loop.to_end ((supp _).mpr hu)).then_visit (loop.seen ((supp _).mpr hv))
    single := by
      intro j eq v hv
      cases eq
      have m := (supp v).mpr hv
      have disj : v = y ∨ v = z := by simpa using m
      simp [a,disj] }
  exact ⟨c,loop,supp,rfl⟩

theorem all_pieces : N.AllPieces U.letters :=
  ⟨fun _ _ _ path sites nd => U.ordinary_exists path sites nd,U.dimer_exists⟩

end Undirected
end
end Forest.Network
