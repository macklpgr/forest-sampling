import EraseSound
import Stopping

namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} [Fintype E] {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {F : ForestMap V} {par : V → Option E}
    {D : V → Prop} {s x : V} {ss p d : List V} {tip : Option V}
    {w : Tape V E} {rank : V → Nat}

def ParentEdges (N : Network V E) (F : ForestMap V) (par : V → Option E) :=
  ∀ v, (F.next v = v → par v = none) ∧
    (F.next v ≠ v → ∃ e, par v = some e ∧ N.other v e = some (F.next v))

def initial (s : V) (ss : List V) (D : V → Prop) (nd : ss.Nodup) (fresh : ¬D s) :
    Live V := ⟨D,ss,[],s,nd,by simp,by simp,by simp,fresh⟩

def Valid (N : Network V E) (D : V → Prop) (ss : List V) (p : List V) (tip : Option V)
    (w : Tape V E) (nd : ss.Nodup) :=
  N.machine.Accept (Live.boot D ss nd) w ∧
  ∀ (a : V) (rest : List V) (h : rest.Nodup) (live : ¬D a),
    ss = a::rest → ∀ x, tip = some x → ¬ D x → N.Lead (initial a rest D h live) p x w

theorem valid_at {nd : (s::ss).Nodup} (live : ¬D s)
    (ok : let a := initial s ss D (List.nodup_cons.mp nd).2 live
          N.machine.Accept (some a) w ∧ ∀ x, tip = some x → ¬D x → N.Lead a p x w) :
    N.Valid D (s::ss) p tip w nd := by
  refine ⟨?_,?_⟩
  · rw [Live.boot,dite_eq_right live]
    exact ok.1
  · intro a rest h ha eq
    cases eq
    exact ok.2

theorem update (h : Steps F.next s p x) (rep : x ∈ p) :
    (fun v => D v ∨ Visits F.next s v) = (fun v => D v ∨ v ∈ active D p) := by
  funext v
  apply propext
  by_cases a : D v <;> simp [active,a,h.full rep]

theorem save_sound (edges : N.ParentEdges F par) (ok : Ordered F rank D (s::ss))
    (nd : (s::ss).Nodup) (st : Starts tip d) (path : Steps F.next s (p++d) x)
    (simple : (p++d).Nodup) (rep : x ∈ p++d) (free : ∀ v ∈ p, ¬D v)
    (tail : N.machine.Accept
      (Live.boot (fun v => D v ∨ Visits F.next s v) ss (List.nodup_cons.mp nd).2) w) :
    N.Valid D (s::ss) p tip (newFinal (L.spelling par) D (p++d) ++ w) nd := by
  rw [update path rep] at tail
  by_cases old : D s
  · have empty : active D (p++d) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have a := List.mem_filter.mp hv
      exact (of_decide_eq_true a.2) ((path.seen a.1).closed old ok.closed)
    constructor
    · simp only [empty,List.not_mem_nil,or_false] at tail
      simpa [Live.boot,old,newFinal,empty] using tail
    · intro a rest h ha eq
      cases eq
      exact (ha old).elim
  apply valid_at old
  let a := initial s ss D (List.nodup_cons.mp nd).2 old
  change N.machine.Accept (some a) _ ∧ ∀ x, tip = some x → ¬D x → N.Lead a p x _
  rcases ok.save_cases path simple rep st.1 with
    ⟨_,_,rfl,rfl,fixed⟩|⟨b,z,_,_,walk,done⟩
  · have eq : active D ([]++[s]) = [s] := by simp [active,old]
    rw [eq] at tail
    rw [newFinal,eq]
    change N.machine.Accept (some a) ((s,par s)::w) ∧ _
    rw [(edges s).1 fixed]
    constructor
    · apply (N.accept_pop a w).mpr
      simpa [Live.pop,a,initial] using tail
    · intro v h _
      have ev : s = v := Option.some.inj (st.2 v h)
      exact ⟨[],_,a,rfl,.nil _,rfl,ev⟩
  · let path' := active D (p++d)
    change Steps F.next s path' z at walk
    have first : path' ≠ [] := by
      intro h
      rw [h] at walk
      cases walk
      exact old done
    have fresh (v : V) (m : v ∈ path') : ¬D v :=
      of_decide_eq_true (List.mem_filter.mp m).2
    have action (v : V) (m : v ∈ path') :
        ∃ e, par v = some e ∧ N.other v e = some (F.next v) := by
      apply (edges v).2
      intro fixed
      have zv : z = v := (walk.to_end m).closed (T:=fun t => t = v) rfl
        (by intro t h; rwa [h])
      exact fresh v m (zv ▸ done)
    have pathEq : path' = p ++ active D d := by
      have ep : active D p = p := List.filter_eq_self.mpr (by intro z hz; simpa using free z hz)
      unfold path' active
      rw [List.filter_append]
      rw [show p.filter (fun v => decide (¬ D v)) = p from ep]
    have asimple : (a.wait++path').Nodup := simple.filter _
    obtain ⟨t,u,e,g,full,word,last⟩ :=
      along (s:=a) (a:=par) (N:=N) walk first asimple fresh action
    have full' : t.wait++[t.tip] = path' := full
    have endpoint : t.D z := by rw [g.data.1]; exact done
    have save : t.move z = Live.boot (fun v => D v ∨ v ∈ path') ss
        (List.nodup_cons.mp nd).2 := by
      rw [Live.move,dite_eq_left endpoint,Live.save]
      have dl : t.later = ss := g.data.2.1
      have q : t.D = D := g.data.1
      have he : (fun v => t.D v ∨ v ∈ t.wait ∨ v = t.tip) =
          (fun v => D v ∨ v ∈ path') := by
        funext v; simp [q,← full']
      rw [he]
      congr 1
    change N.machine.Accept (some a) (spelled par path' ++ w) ∧
      ∀ x, tip = some x → ¬D x → N.Lead a p x (spelled par path' ++ w)
    rw [word,List.append_assoc,List.singleton_append]
    constructor
    · rw [g.accept,N.accept_edge _ _ last,save]
      exact tail
    · intro v h hv
      have start : Starts tip (active D d) := by
        cases d with
        | nil => exact (st.1 rfl).elim
        | cons x d =>
          have ex : x = v := Option.some.inj (st.2 v h)
          subst x
          exact ⟨by simp [active,hv],by simp [active,hv,h]⟩
      exact g.lead rfl start (full'.trans pathEq) _ h

end
end Forest.Network
