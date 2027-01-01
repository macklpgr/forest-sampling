import Concrete

/-! Push-only portions of a walk. They are used to insert an erased cycle
at the exact point its incoming stack was waiting. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E : Type} {N : Network V E}

abbrev Tape (V E : Type) := List (V × Option E)

inductive Grow (N : Network V E) : Live V → Tape V E → Live V → Prop
  | nil (s : Live V) : Grow N s [] s
  | cons {s t : Live V} {w : Tape V E} {e : E} {x : V}
      (toX : N.other s.tip e = some x) (active : ¬s.D x)
      (fresh : x ∉ s.wait) (ne : x ≠ s.tip) :
      Grow N (s.push x active fresh ne) w t →
      Grow N s ((s.tip,some e)::w) t

variable {s t u : Live V} {w w' : Tape V E} {p : List V} {x y : V}

namespace Grow

theorem data (h : N.Grow s w t) :
    t.D = s.D ∧ t.later = s.later ∧ t.wait = s.wait ++ w.map Prod.fst := by
  induction h with
  | nil => simp
  | cons _ _ _ _ _ ih =>
    refine ⟨ih.1,ih.2.1,?_⟩
    simp [ih.2.2,Live.push]

theorem append (a : N.Grow s w t) (b : N.Grow t w' u) : N.Grow s (w++w') u := by
  induction a with
  | nil => exact b
  | cons e h f n _ ih => exact .cons e h f n (ih b)

theorem accept [Fintype E] (a : N.Grow s w t) (r : Tape V E) :
    N.machine.Accept (some s) (w++r) ↔ N.machine.Accept (some t) r := by
  induction a with
  | nil => rfl
  | cons e h f n _ ih =>
    rw [List.cons_append,N.accept_edge _ _ e,Live.move,dite_eq_right h,dite_eq_right f,
      dite_eq_right n]
    exact ih

theorem at_prefix (g : N.Grow s w t) {p q : List V}
    (e : w.map Prod.fst ++ [t.tip] = p ++ x::q) :
    ∃ a b r, w = a++b ∧ N.Grow s a r ∧ r.wait = s.wait ++ p ∧ r.tip = x := by
  induction g generalizing p with
  | @nil s =>
    have a := congrArg List.length e
    simp at a
    have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact ⟨[],[],s,rfl,.nil _,by simp,by simpa using congrArg List.head? e⟩
  | @cons s t w v z toZ active fresh ne h ih =>
    cases p with
    | nil =>
      exact ⟨[],_,s,rfl,.nil _,by simp,by simpa using congrArg List.head? e⟩
    | cons y p =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at e
      obtain ⟨a,b,r,eq,k,d,u⟩ := ih e.2
      refine ⟨(s.tip,some v)::a,b,r,by rw [List.cons_append,eq],.cons toZ active fresh ne k,
        ?_,u⟩
      simp [d,Live.push,e.1]

end Grow

def Lead (N : Network V E) (s : Live V) (p : List V) (x : V) (w : Tape V E) :=
  ∃ a b r, w = a++b ∧ N.Grow s a r ∧ r.wait = p ∧ r.tip = x

theorem Grow.lead (g : N.Grow s w t) (empty : s.wait = []) {d : List V}
    {tip : Option V} (st : Starts tip d)
    (path : t.wait ++ [t.tip] = p ++ d) (r : Tape V E) (hit : tip = some x) :
    N.Lead s p x (w++r) := by
  rw [g.data.2.2,empty,List.nil_append] at path
  cases d with
  | nil => exact (st.1 rfl).elim
  | cons a d =>
    have := Option.some.inj (st.2 x hit)
    subst a
    obtain ⟨u,v,z,e,h,b,k⟩ := g.at_prefix path
    exact ⟨u,v++r,z,by rw [e,List.append_assoc],h,by simpa [empty] using b,k⟩

def spelled (f : V → Option E) (p : List V) := p.map (fun v => (v,f v))

/-- The last letter is left out of the push-only portion. It can either
save a path or close an ordinary cycle. -/
theorem along {f : V → V} {a : V → Option E} {z : V}
    (path : Steps f s.tip p z) (nonempty : p ≠ [])
    (nd : (s.wait++p).Nodup) (free : ∀ v ∈ p, ¬s.D v)
    (ok : ∀ v ∈ p, ∃ e, a v = some e ∧ N.other v e = some (f v)) :
    ∃ t w e, N.Grow s w t ∧ t.wait ++ [t.tip] = s.wait ++ p ∧
      spelled a p = w ++ [(t.tip,some e)] ∧ N.other t.tip e = some z := by
  induction p generalizing s with
  | nil => contradiction
  | cons y p ih =>
    have eq := path.same_start
    subst y
    obtain ⟨e,act,arrow⟩ := ok s.tip (by simp)
    have rest : Steps f (f s.tip) p z := by cases path; assumption
    cases p with
    | nil =>
      have last : f s.tip = z := by cases rest; rfl
      exact ⟨s,[],e,.nil _,rfl,by simp [spelled,act],by rwa [← last]⟩
    | cons v p =>
      have := rest.same_start
      subst v
      have hv : ¬s.D (f s.tip) := free _ (by simp)
      have hf : f s.tip ∉ s.wait := fun h =>
        (List.nodup_append.mp nd).2.2 _ h _ (by simp) rfl
      have hn : f s.tip ≠ s.tip := fun he => N.loopless s.tip e (by rwa [he] at arrow)
      let b := s.push _ hv hf hn
      have nb : (b.wait ++ (f s.tip :: p)).Nodup := by simpa [b,Live.push] using nd
      obtain ⟨t,w,j,g,a',b',c⟩ := ih (s:=b) rest (by simp) nb
        (fun v h => free _ (List.mem_cons_of_mem _ h))
        (fun v h => ok _ (List.mem_cons_of_mem _ h))
      refine ⟨t,(s.tip,some e)::w,j,.cons arrow hv hf hn g,?_,?_,c⟩
      · simpa [b,Live.push] using a'
      · simp only [spelled,List.map_cons,act,List.cons_append] at b' ⊢
        rw [b']

end
end Forest.Network
