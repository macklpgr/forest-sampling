import SkipLaw

/-! Split an actual accepted word at the first singleton pop. Until that
pop, the bottom of the stack is fixed and no vertex has been finished. -/
namespace Forest.Network
noncomputable section
open Classical
open scoped ENNReal
variable {V E : Type} [Fintype E] {N : Network V E} {s t : Live V}
    {v : V} {o : Order V} {j : V × Option E} {w : Tape V E}

/-- A finite round ending at a singleton pop. The other instructions
must be legal machine steps, and none can be an earlier singleton pop. -/
inductive PopRound (N : Network V E) : Live V → Tape V E → Prop
  | stop {s : Live V} : s.wait = [] → PopRound N s [(s.tip,none)]
  | next {s t : Live V} {j : V × Option E} {w : Tape V E} : N.machine.legal (some s) j → ¬ (j.2 = none ∧ s.wait = []) →
      N.machine.step (some s) j = some t → PopRound N t w → PopRound N s (j::w)

theorem PopRound.unique {w' a b : Tape V E} (p : N.PopRound s w) (q : N.PopRound s w')
    (eq : w ++ a = w' ++ b) : w = w' ∧ a = b := by
  induction p generalizing w' with
  | stop empty =>
    cases q with
    | stop => exact ⟨rfl,(List.cons.inj eq).2⟩
    | next _ ne _ _ =>
      have e := (List.cons.inj eq).1
      exact (ne ⟨by rw [← e],empty⟩).elim
  | next _ ne step _ ih =>
    cases q with
    | stop empty =>
      have e := (List.cons.inj eq).1
      exact (ne ⟨by rw [e],empty⟩).elim
    | next _ _ step' r =>
      obtain ⟨h,k⟩ := List.cons.inj eq
      cases h
      cases Option.some.inj (step.symm.trans step')
      obtain ⟨rfl,rfl⟩ := ih r k
      exact ⟨rfl,rfl⟩

namespace Opening

def start (o : Order V) (v : V) : Live V where
  D := fun _ => False
  later := o.vertices.erase v
  wait := []
  tip := v
  order := o.once.erase v
  nd := by simp
  fresh := by simp
  free := by simp
  active := by simp

def rest (o : Order V) (v : V) :=
  Live.boot (fun x => x = v) (o.first v).vertices (o.first v).once

structure Active (o : Order V) (v : V) (s : Live V) : Prop where
  frozen : s.D = fun _ => False
  later : s.later = o.vertices.erase v
  bottom : (s.wait ++ [s.tip]).head? = some v

theorem initial (o : Order V) (v : V) : Active o v (start o v) := ⟨rfl,rfl,rfl⟩

theorem boot (o : Order V) (v : V) :
    Live.boot (fun _ => False) (o.first v).vertices (o.first v).once = some (start o v) := by
  simp [Order.first,Live.boot,start]

theorem Active.finish (h : Active o v s) (empty : s.wait = []) : s.pop = rest o v := by
  have tip : s.tip = v := by simpa [empty] using h.bottom
  rw [Live.pop,dite_eq_left empty]
  have done : (fun x => s.D x ∨ x = s.tip) = (fun x => x = v) := by simp [h.frozen,tip]
  rw [done]
  unfold rest
  simp only [Order.first,Live.boot,↓reduceDIte]
  congr 1
  exact h.later

theorem Active.shorten (h : Active o v s) (x : V) (l r : List V)
    (eq : s.wait = l ++ x::r) : Active o v (s.shorten x l r eq) := by
  refine ⟨h.frozen,h.later,?_⟩
  change (l ++ [x]).head? = some v
  cases l <;> simpa [eq] using h.bottom

theorem Active.move (h : Active o v s) (x : V) :
    ∃ t, s.move x = some t ∧ Active o v t := by
  have free : ¬ s.D x := by simp [h.frozen]
  rw [Live.move,dite_eq_right free]
  split
  · exact ⟨_,rfl,h.shorten ..⟩
  split
  · exact ⟨s,rfl,h⟩
  · refine ⟨_,rfl,h.frozen,h.later,?_⟩
    change ((s.wait ++ [s.tip]) ++ [x]).head? = some v
    rw [List.head?_append,h.bottom]
    rfl

theorem Active.advance (h : Active o v s) (notStop : ¬ (j.2 = none ∧ s.wait = [])) :
    ∃ t, N.machine.step (some s) j = some t ∧ Active o v t := by
  rcases j with ⟨x,_|e⟩
  · have nonempty : s.wait ≠ [] := fun k => notStop ⟨rfl,k⟩
    obtain ⟨l,y,eq⟩ := Live.last_split nonempty
    exact ⟨_,s.pop_last _ _ eq,h.shorten ..⟩
  · change ∃ t, (match N.other s.tip e with | none => some s | some y => s.move y) =
        some t ∧ Active o v t
    cases N.other s.tip e with
    | none => exact ⟨s,rfl,h⟩
    | some y => exact h.move y

theorem join (h : Active o v s) (p : N.PopRound s w) (r : N.SkipWords o v) :
    N.machine.Accept (some s) (w ++ r.val) := by
  induction p with
  | stop empty =>
    rw [List.singleton_append,N.accept_pop,h.finish empty]
    exact r.property
  | next legal ne step _ ih =>
    rw [List.cons_append,Machine.Accept,step]
    obtain ⟨t,eq,ht⟩ := h.advance (N := N) ne
    cases Option.some.inj (eq.symm.trans step)
    exact ⟨by simp [machine],legal,ih ht⟩

theorem split (h : Active o v s) (word : N.machine.Accept (some s) w) :
    ∃ a, N.PopRound s a ∧ ∃ r : N.SkipWords o v, a ++ r.val = w := by
  induction w generalizing s with
  | nil => simp [Machine.Accept,machine] at word
  | cons j w ih =>
    rw [Machine.Accept] at word
    obtain ⟨_,legal,tail⟩ := word
    by_cases stop : j.2 = none ∧ s.wait = []
    · have eq : j = (s.tip,none) := Prod.ext legal.1 stop.1
      subst j
      have next : N.machine.step (some s) (s.tip,none) = rest o v := h.finish stop.2
      rw [next] at tail
      exact ⟨_,.stop stop.2,⟨w,tail⟩,rfl⟩
    · obtain ⟨t,step,ht⟩ := h.advance (N := N) stop
      rw [step] at tail
      obtain ⟨a,p,r,eq⟩ := ih ht tail
      exact ⟨_,.next legal stop step p,r,by rw [List.cons_append,eq]⟩

end Opening

abbrev FirstRound (N : Network V E) (o : Order V) (v : V) :=
  {w : Tape V E // N.PopRound (Opening.start o v) w}

/-- The full run factors as its first round followed by a skipped run. -/
def roundEquiv (N : Network V E) (o : Order V) (v : V) :
    N.FirstRound o v × N.SkipWords o v ≃ N.Histories (o.first v) :=
  Equiv.ofBijective (fun z => ⟨z.1.val ++ z.2.val,by
    rw [Opening.boot]
    exact Opening.join (Opening.initial o v) z.1.property z.2⟩) (by
    constructor
    · rintro ⟨a,r⟩ ⟨b,t⟩ eq
      have e : a.val ++ r.val = b.val ++ t.val := congrArg Subtype.val eq
      obtain ⟨k,l⟩ := a.property.unique b.property e
      exact Prod.ext (Subtype.ext k) (Subtype.ext l)
    · rintro ⟨w,h⟩
      rw [Opening.boot] at h
      obtain ⟨a,p,r,eq⟩ := Opening.split (Opening.initial o v) h
      exact ⟨(⟨a,p⟩,r),Subtype.ext eq⟩)

set_option pp.fullNames true
#print axioms Forest.Network.roundEquiv
end
end Forest.Network
