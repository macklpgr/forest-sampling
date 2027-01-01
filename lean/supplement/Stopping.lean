import Blocks

/-! Why silently following frozen vertices is safe, and why the stop at
an unfrozen root must occur at a singleton stack. -/
namespace Forest.Pieces.Turns
noncomputable section
open Classical
variable {V : Type} {F : ForestMap V} {D : V → Prop}
  {s x : V} {ss p d : List V} {rank : V → Nat}

/-- The order and the orientation hypotheses in the walk. Self pointers
are roots. Every currently unfinished vertex occurs in the remaining list. -/
structure Ordered (F : ForestMap V) (rank : V → Nat) (D : V → Prop) (ss : List V) : Prop where
  increasing : ss.Pairwise (fun u v => rank u < rank v)
  least : ∀ u v, Visits F.next u v → F.next v = v → rank v ≤ rank u
  covers : ∀ v, ¬ D v → v ∈ ss
  closed : ∀ v, D v → D (F.next v)

theorem Ordered.next_start (ok : Ordered F rank D (s::ss)) :
    Ordered F rank (fun v => D v ∨ Visits F.next s v) ss := by
  refine ⟨(List.pairwise_cons.mp ok.increasing).2,ok.least,?_,?_⟩
  · intro v h
    rcases List.mem_cons.mp (ok.covers v (fun hv => h (.inl hv))) with rfl|mem
    · exact (h (.inr (.self ..))).elim
    · exact mem
  · exact fun v h => h.imp (ok.closed v) Visits.step

/-- The active filter in a finishing round really is a prefix. It stops
on arrival at the first frozen vertex. -/
theorem first_frozen (closed : ∀ v, D v → D (F.next v)) (path : Steps F.next s p x)
    (finish : D x) : ∃ b z, p = active D p ++ b ∧ (∀ v ∈ b, D v) ∧
      Steps F.next s (active D p) z ∧ D z := by
  induction path with
  | nil => exact ⟨[],_,rfl,by simp,.nil _,finish⟩
  | @cons v l z h ih =>
    by_cases hv : D v
    · have all : ∀ u ∈ v::l, D u := fun u hu =>
        ((Steps.cons h).seen hu).closed hv closed
      have none : active D (v::l) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u mu
        have a := List.mem_filter.mp mu
        exact (of_decide_eq_true a.2) (all u a.1)
      rw [none]
      exact ⟨_,v,rfl,all,.nil _,hv⟩
    · obtain ⟨b,t,e,a,k,f⟩ := ih finish
      have step : active D (v::l) = v :: active D l := by simp [active,hv]
      rw [step]
      exact ⟨b,t,congrArg (List.cons v) e,a,.cons k,f⟩

theorem Ordered.singleton (ok : Ordered F rank D (s::ss))
    (path : Steps F.next s (p++d) x) (nd : (p++d).Nodup)
    (rep : x ∈ p++d) (new : d ≠ []) (live : ¬D x) :
    x = s ∧ p = [] ∧ d = [s] ∧ F.next s = s := by
  have fixed := ForestMap.stop path rep
  have hx : x = s := by
    rcases List.mem_cons.mp (ok.covers x live) with e|m
    · exact e
    · exact (Nat.not_lt_of_le (ok.least s x path.visits fixed)
        ((List.pairwise_cons.mp ok.increasing).1 x m)).elim
  subst x
  have one : Steps F.next s [s] s := by
    apply Steps.cons
    rw [fixed]
    exact .nil _
  have eq := (path.unique one rep (by simp) nd (by simp)).1
  have ep : p = [] := by
    apply List.length_eq_zero_iff.mp
    have a := congrArg List.length eq
    have b : d.length ≠ 0 := fun h => new (List.length_eq_zero_iff.mp h)
    simp only [List.length_append,List.length_cons,List.length_nil] at a
    omega
  exact ⟨rfl,ep,by simpa [ep] using eq,fixed⟩

theorem Ordered.save_cases (ok : Ordered F rank D (s::ss))
    (path : Steps F.next s (p++d) x) (nd : (p++d).Nodup)
    (rep : x ∈ p++d) (new : d ≠ []) :
    (¬ D s ∧ x = s ∧ p = [] ∧ d = [s] ∧ F.next s = s) ∨
    (∃ b z, p++d = active D (p++d) ++ b ∧ (∀ v ∈ b, D v) ∧
      Steps F.next s (active D (p++d)) z ∧ D z) := by
  by_cases finish : D x
  · exact .inr (first_frozen ok.closed path finish)
  · have a := ok.singleton path nd rep new finish
    exact .inl ⟨a.1 ▸ finish,a⟩

/-- For a two-cycle, the closing departure is new. The incoming
departure can be old. Exactly that last incoming edge is popped. -/
theorem dimer_split {y z : V} {u : List V} (new : d ≠ [])
    (e : p++d = u++[y,z]) : ∃ b, d = b ++ [z] ∧ p++b = u++[y] := by
  have split : ∃ b k, d = b ++ [k] := by
    cases h : d.reverse with
    | nil => exact (new (by simpa using congrArg List.reverse h)).elim
    | cons k a => exact ⟨a.reverse,k,by simpa using congrArg List.reverse h⟩
  obtain ⟨b,k,eq⟩ := split
  subst d
  have h : (p++b)++[k] = (u++[y])++[z] := by simpa using e
  have hk : k = z := by
    have hr := congrArg List.reverse h
    simpa using (congrArg List.head? hr)
  subst k
  exact ⟨b,rfl,List.append_cancel_right h⟩

end
end Forest.Pieces.Turns
