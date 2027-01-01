import Branches

/-! Read the output directly from the raw instructions. On a push or
an erasure keep as many letters as the successor's waiting path requires.
On a round boundary commit the completed path and start with no letters.
The evaluator does not refer to an orientation, a heap, or a catalogue. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} [Fintype E] {N : Network V E}
    {s t : Live V} {a b w : Tape V E} {ss : List V} {D : V → Prop}
    {P : Pieces V C} {A : P.Turns} {L : A.Letters E}
    {par : V → Option E} {l : List C}

def edgeSet (w : Tape V E) := Finset.univ.filter (fun e => ∃ v, (v,some e) ∈ w)

def saved (N : Network V E) : Option (Live V) → Tape V E → Tape V E → Finset E
  | none,_,_ => ∅
  | some _,_,[] => ∅
  | some u,p,j::tail =>
    match N.machine.step (some u) j with
    | none => edgeSet (p++[j])
    | some v =>
      if v.later.length < u.later.length then
        edgeSet (p++[j]) ∪ saved N (some v) [] tail
      else saved N (some v) ((p++[j]).take v.wait.length) tail

theorem Grow.saved (h : N.Grow s w t) (p : Tape V E) (len : p.length = s.wait.length)
    (tail : Tape V E) :
    N.saved (some s) p (w++tail) = N.saved (some t) (p++w) tail := by
  induction h generalizing p with
  | nil => simp
  | @cons s t w e x edge live fresh ne g ih =>
    let z := s.push x live fresh ne
    have step : N.machine.step (some s) (s.tip,some e) = some z := by
      simp [machine,edge,Live.move,live,fresh,ne,z]
    have eq : (p++[(s.tip,some e)]).length = z.wait.length := by
      simp [len,z,Live.push]
    have same : ¬z.later.length < s.later.length := Nat.lt_irrefl _
    rw [List.cons_append,Network.saved,step]
    simp only [same,↓reduceIte,← eq,List.take_length]
    rw [ih _ eq]
    simp

theorem Cut.saved_finish {nd : ss.Nodup} (h : N.Cut s w (Live.boot D ss nd))
    (start : s.wait = []) (later : s.later = ss) (tail : Tape V E) :
    N.saved (some s) [] (w++tail) =
      edgeSet w ∪ N.saved (Live.boot D ss nd) [] tail := by
  obtain ⟨u,t,j,rfl,g,_,step⟩ := h
  rw [List.append_assoc,List.singleton_append,g.saved [] (by simp [start]),
    List.nil_append,Network.saved,step]
  cases eq : Live.boot D ss nd with
  | none => simp [Network.saved]
  | some z =>
    have lt : z.later.length < t.later.length := by
      rw [g.data.2.1,later]; exact (boot_less eq).2
    simp [lt]

theorem Cut.saved_erase (h : N.Cut s (a++b) (some t))
    (start : s.wait = []) (later : t.later = s.later) (len : t.wait.length = a.length)
    (prefixWalk : N.Grow s a t) (tail : Tape V E) :
    N.saved (some s) [] ((a++b)++tail) = N.saved (some s) [] (a++tail) := by
  rw [prefixWalk.saved [] (by simp [start]),List.nil_append]
  obtain ⟨u,z,j,eq,g,_,step⟩ := h
  have keep : (u++[j]).take t.wait.length = a := by
    rw [← eq,len,List.take_left]
  rw [eq,List.append_assoc,List.singleton_append,g.saved [] (by simp [start]),
    List.nil_append,Network.saved,step]
  have same : ¬t.later.length < z.later.length := by rw [later,g.data.2.1];simp
  simp [same,keep]

def committed (D : V → Prop) (par : V → Option E) :=
  Finset.univ.filter (fun e => ∃ v, D v ∧ par v = some e)

theorem commit (word : spelled par (a.map Prod.fst) = a) :
    committed (fun v => D v ∨ v ∈ a.map Prod.fst) par =
      committed D par ∪ edgeSet a := by
  ext e
  simp only [committed,edgeSet,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,h,lab⟩
    rcases h with old|new
    · exact .inl ⟨v,old,lab⟩
    · right
      refine ⟨v,?_⟩
      have m : (v,par v) ∈ spelled par (a.map Prod.fst) := List.mem_map.mpr ⟨v,new,rfl⟩
      rwa [word,lab] at m
  · rintro (⟨v,h,lab⟩|⟨v,h⟩)
    · exact ⟨v,.inl h,lab⟩
    · rw [← word] at h
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      exact ⟨x,.inr hx,(Prod.mk.inj eq).2⟩

theorem Decoded.saved (h : N.Decoded L par D ss w l) (nd : ss.Nodup) :
    committed D par ∪ N.saved (Live.boot D ss nd) [] w = labels par := by
  induction h with
  | done complete => simp [committed,complete,Live.boot,Network.saved,labels]
  | skip old _ ih =>
    rw [Live.boot,dite_eq_left old]
    exact ih _
  | @save D U v ss a b l n live cut eq word _ ih =>
    rw [Live.boot,dite_eq_right live]
    have out := cut.saved_finish rfl rfl b
    change N.saved (some (initial v ss D n live)) [] (a++b) = _ at out
    change committed D par ∪ N.saved (some (initial v ss D n live)) [] (a++b) = _
    rw [out,← Finset.union_assoc,← commit word,← eq]
    exact ih _
  | @erase D v ss a b h c l r n live cut later len _ grow _ ih =>
    have prior := ih nd
    rw [Live.boot,dite_eq_right live] at prior ⊢
    have out := cut.saved_erase rfl later len grow b
    change committed D par ∪ N.saved (some (initial v ss D n live)) [] _ = _
    rw [out]
    exact prior

end
end Forest.Network
