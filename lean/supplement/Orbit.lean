import Replay

namespace Forest.Pieces
noncomputable section
open Classical
variable {V C : Type} {P : Pieces V C} {f g : V → V} {s x y z : V} {p q : List V}

theorem Visits.then_visit (a : Visits f s x) (b : Visits f x y) : Visits f s y := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨j+i, Function.iterate_add_apply ..⟩

/-- An ordered list of departure vertices; the last arrival is separate. -/
inductive Steps (f : V → V) : V → List V → V → Prop
| nil (u) : Steps f u [] u
| cons {u l t} : Steps f (f u) l t → Steps f u (u::l) t

namespace Steps

theorem append {q : List V} (h : Steps f s p x) (k : Steps f x q y) :
    Steps f s (p++q) y := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem divide (h : Steps f s (p++q) y) : ∃ x, Steps f s p x ∧ Steps f x q y := by
  induction p generalizing s with
  | nil => exact ⟨s,.nil s,h⟩
  | cons a p ih =>
    cases h with
    | cons k =>
      obtain ⟨m,u,t⟩ := ih k
      exact ⟨m,.cons u,t⟩

theorem same_start (h : Steps f s (x::p) y) : s = x := by cases h; rfl

theorem visits (h : Steps f s p x) : Visits f s x := by
  induction h with
  | nil => exact .self _ _
  | @cons u l t _ ih => exact ((Visits.self f u).step).then_visit ih

theorem seen (h : Steps f s p x) (e : y ∈ p) : Visits f s y := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem e
  obtain ⟨u,hu,hv⟩ := h.divide
  rw [← hv.same_start]
  exact hu.visits

theorem to_end (h : Steps f s p x) (e : y ∈ p) : Visits f y x := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem e
  obtain ⟨u,_,hv⟩ := h.divide
  rw [← hv.same_start]
  exact hv.visits

theorem closed (h : Steps f s p x) (e : y ∈ p) : f y ∈ p ∨ f y = x := by
  induction h with
  | nil => contradiction
  | @cons u l t h ih =>
    rcases List.mem_cons.mp e with rfl|m
    · cases l with
      | nil => right; cases h; rfl
      | cons a l => left; rw [h.same_start]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact (ih m).imp_left (List.mem_cons_of_mem _)

theorem change (h : Steps f s p x) (eq : ∀ u ∈ p, f u = g u) : Steps g s p x := by
  induction h with
  | nil => exact .nil _
  | @cons u l t h ih =>
    apply Steps.cons
    rw [← eq u (by simp)]
    exact ih (fun v hv => eq v (List.mem_cons_of_mem _ hv))

theorem compare (a : Steps f s p x) (b : Steps f s q y) :
    (∃ l, q = p ++ l ∧ Steps f x l y) ∨ (∃ l, p = q ++ l ∧ Steps f y l x) := by
  induction a generalizing q y with
  | nil => exact .inl ⟨q,rfl,b⟩
  | @cons u l t h ih =>
    cases b with
    | nil => exact .inr ⟨_,rfl,.cons h⟩
    | cons k =>
      rcases ih k with ⟨w,rfl,t⟩|⟨w,e,t⟩
      · exact .inl ⟨w,rfl,t⟩
      · exact .inr ⟨w,by simp [e],t⟩

theorem stuck (_h : Steps f s p x) (e : x ∈ p) (k : Steps f x q y)
    (nd : (p++q).Nodup) : q = [] ∧ x = y := by
  cases k with
  | nil => exact ⟨rfl,rfl⟩
  | cons => exact ((List.nodup_append.mp nd).2.2 _ e _ (by simp) rfl).elim

theorem unique (a : Steps f s p x) (b : Steps f s q y) (ha : x ∈ p) (hb : y ∈ q)
    (na : p.Nodup) (nb : q.Nodup) : p = q ∧ x = y := by
  rcases a.compare b with ⟨l,rfl,t⟩|⟨l,rfl,t⟩
  · obtain ⟨rfl,rfl⟩ := a.stuck ha t nb
    simp
  · obtain ⟨rfl,rfl⟩ := b.stuck hb t na
    simp

/-- A pending simple path can be continued to the first repetition. -/
theorem extend (vertices : List V) (all : ∀ v, v ∈ vertices)
    (a : Steps f s p x) (na : p.Nodup) (fresh : x ∉ p) :
    ∃ d u, Steps f s (p++d) u ∧ (p++d).Nodup ∧ u ∈ p++d := by
  induction m : vertices.length - p.length using Nat.strongRecOn generalizing p x with
  | ind m ih =>
    have step : Steps f s (p++[x]) (f x) := a.append (.cons (.nil _))
    have nd : (p++[x]).Nodup := by
      rw [List.nodup_append]
      refine ⟨na,by simp,?_⟩
      intro z hz y hy eq
      simp only [List.mem_singleton] at hy
      exact fresh ((eq.trans hy) ▸ hz)
    by_cases cycle : f x ∈ p++[x]
    · exact ⟨[x],f x,step,nd,cycle⟩
    have bound := nd.length_le_of_subset (l₂:=vertices) (fun _ _ => all _)
    simp only [List.length_append,List.length_cons,List.length_nil] at bound
    obtain ⟨d,u,h,g,k⟩ := ih (vertices.length-(p++[x]).length)
      (by simp; omega) step nd cycle rfl
    exact ⟨x::d,u,by simpa using h,by simpa using g,by simpa using k⟩

/-- The first repeated vertex splits the departures into a surviving
prefix and a complete return segment. -/
theorem split_return (h : Steps f s p x) (e : x ∈ p) :
    ∃ u t, p = u ++ x::t ∧ Steps f s u x ∧ Steps f x (x::t) x := by
  obtain ⟨u,t,rfl⟩ := List.append_of_mem e
  obtain ⟨y,hu,ht⟩ := h.divide
  have := ht.same_start
  subst y
  exact ⟨u,t,rfl,hu,ht⟩

theorem trap (h : Steps f s p s) (m : s ∈ p) (u : V) (e : u ∈ p) : f u ∈ p :=
  (h.closed e).elim id (fun eq => eq.symm ▸ m)

end Steps

namespace Turns
variable {A : P.Turns} {F : ForestMap V} {l : List C} {c : C}

/-- A reachable ready piece is exactly the first closed segment. -/
theorem first_cycle (seen : A.Seen F s l c) (ready : P.Ready l c)
    (s₀ : Visits (A.front F l) s x) (loop : Steps (A.front F l) x p x) (m : x ∈ p) :
    ∀ u, u ∈ p ↔ P.hits c u := by
  let f := A.front F l
  obtain ⟨y,hy,cy⟩ := seen
  have pointers (v : V) (hv : P.hits c v) : f v = A.next c v := by
    simp [f,front,ready v hv]
  have stable (v : V) (hv : P.hits c v) : P.hits c (f v) := by
    rw [pointers v hv]
    exact A.stay c v hv
  have cx : P.hits c x := by
    rcases hy.comparable s₀ with h|h
    · exact h.closed cy stable
    · have ym := h.closed (T := fun u => u ∈ p) m (loop.trap m)
      exact (loop.to_end ym).closed cy stable
  intro u
  constructor
  · exact fun e => (loop.seen e).closed cx stable
  · intro cu
    have inv : ∀ z, P.hits c z ∧ z ∈ p → P.hits c (A.next c z) ∧ A.next c z ∈ p := by
      intro z hz
      exact ⟨A.stay c z hz.1,by rw [← pointers z hz.1]; exact loop.trap m _ hz.2⟩
    exact ((A.around c x u cx cu).closed (T:=fun z => P.hits c z ∧ z ∈ p) ⟨cx,m⟩ inv).2

/-- All previous waiting departures are preserved. The return segment
is exactly the specified piece and nothing on the surviving prefix has
its next pointer changed by this deletion. -/
theorem extend_to_erase (vertices : List V) (all : ∀ v, v ∈ vertices)
    (seen : A.Seen F s (c::l) c) (path : Steps (A.front F (c::l)) s p x)
    (fresh : x ∉ p) (nd : p.Nodup) :
    ∃ d u t y, p++d = u ++ y::t ∧ (p++d).Nodup ∧
      Steps (A.front F (c::l)) s (p++d) y ∧
      Steps (A.front F l) s u y ∧ y ∉ u ∧
      Steps (A.next c) y (y::t) y ∧ (∀ z, z ∈ y::t ↔ P.hits c z) ∧
      (∀ z ∈ u, P.trace (c::l) z = P.trace l z) := by
  obtain ⟨d,y,a,b,k⟩ := path.extend vertices all nd fresh
  obtain ⟨u,t,e,hu,ht⟩ := a.split_return k
  have support := first_cycle seen (fun z hz => by simp [hz]) hu.visits ht (by simp)
  have disj := (List.nodup_append.mp (e ▸ b : (u ++ y::t).Nodup)).2.2
  have keep (z) (hz : z ∈ u) : P.trace (c::l) z = P.trace l z :=
    P.no (fun hc => disj z hz z ((support z).mpr hc) rfl) _
  refine ⟨d,u,t,y,e,b,a,hu.change ?_,fun he => disj y he y (by simp) rfl,ht.change ?_,
    support,keep⟩
  · intro z hz; simp [front,keep z hz]
  · intro z hz; simp [front,(support z).mp hz]

end Turns
end
end Forest.Pieces
