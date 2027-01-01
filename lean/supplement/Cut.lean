import Advance

namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E : Type} [Fintype E] {N : Network V E}
    {s t t' : Live V} {w w' r r' : Tape V E} {j j' : V × Option E}

def Closing (N : Network V E) (s : Live V) (j : V × Option E) :=
  ∀ u, N.machine.step (some s) j = some u → u.wait.length ≤ s.wait.length

theorem not_closing {x : V} {e : E} (toX : N.other s.tip e = some x)
    (active : ¬s.D x) (fresh : x ∉ s.wait) (ne : x ≠ s.tip) :
    ¬ N.Closing s (s.tip,some e) := by
  intro bad
  have h := bad (s.push _ active fresh ne) (by
    change (match N.other s.tip e with
      | none => some s
      | some x => s.move x) = _
    rw [toX]
    exact (by simp [Live.move,active,fresh,ne]))
  simp [Live.push] at h

theorem Grow.finish_unique (a : N.Grow s w t) (b : N.Grow s w' t')
    (ha : N.Closing t j) (hb : N.Closing t' j')
    (eq : w ++ j::r = w' ++ j'::r') :
    w = w' ∧ j = j' ∧ t = t' ∧ r = r' := by
  induction a generalizing w' with
  | nil =>
    cases b with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      exact ⟨rfl,eq.1,rfl,eq.2⟩
    | cons e h f ne _ =>
      have := (List.cons.inj eq).1
      subst j
      exact (not_closing e h f ne ha).elim
  | @cons s t w e x edge live fresh ne _ ih =>
    cases b with
    | nil =>
      have := (List.cons.inj eq).1
      subst j'
      exact (not_closing edge live fresh ne hb).elim
    | @cons _ _ u f y arrow active fr n g =>
      simp only [List.cons_append,List.cons.injEq,Prod.mk.injEq,
        Option.some.injEq,true_and] at eq
      obtain ⟨rfl,eq⟩ := eq
      have := Option.some.inj (edge.symm.trans arrow)
      subst y
      obtain ⟨e',b',c',d'⟩ := ih g ha eq
      exact ⟨congrArg (List.cons _) e',b',c',d'⟩

def Cut (N : Network V E) (s : Live V) (w : Tape V E) (out : Option (Live V)) :=
  ∃ a t j, w = a++[j] ∧ N.Grow s a t ∧ N.Closing t j ∧ N.machine.step (some t) j = out

theorem Cut.unique {a b : Option (Live V)} (p : N.Cut s w a) (q : N.Cut s w' b)
    (e : w++r = w'++r') : w = w' ∧ a = b ∧ r = r' := by
  obtain ⟨u,t,j,rfl,g,h,rfl⟩ := p
  obtain ⟨v,t',j',rfl,g',h',rfl⟩ := q
  simp only [List.append_assoc,List.singleton_append] at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := g.finish_unique g' h h' e
  exact ⟨rfl,rfl,rfl⟩

theorem boot_less {D : V → Prop} {l : List V} {nd : l.Nodup}
    (h : Live.boot D l nd = some s) : s.wait = [] ∧ s.later.length < l.length := by
  induction l with
  | nil => simp [Live.boot] at h
  | cons v l ih =>
    rw [Live.boot] at h
    split at h
    · obtain ⟨a,b⟩ := ih h
      exact ⟨a,Nat.lt_succ_of_lt b⟩
    · cases h
      simp

theorem save_cut {a : Tape V E} {D : V → Prop} {l : List V} {nd : l.Nodup}
    (g : N.Grow s a t) (h : N.machine.step (some t) j = Live.boot D l nd) :
    N.Cut s (a++[j]) (Live.boot D l nd) := by
  refine ⟨a,t,j,rfl,g,?_,h⟩
  intro u hu
  rw [(boot_less (h.symm.trans hu)).1]
  simp

end
end Forest.Network
