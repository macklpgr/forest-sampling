import Orbit

/-! Expand a replay into individual departures. Stops at old vertices are
represented by following the frozen suffix silently, with no new departures.
A pair (v, some c) records the use at v of the entry for c. A pair (v, none)
is the final forest entry. -/
namespace Forest.Pieces
noncomputable section
open Classical
variable {V C : Type} {P : Pieces V C} {s x y : V} {p q : List V}

theorem Steps.full {f : V → V} (path : Steps f s p x) (rep : x ∈ p) :
    ∀ v, v ∈ p ↔ Visits f s v := by
  intro v
  refine ⟨path.seen,fun h => h.closed (T := fun z => z ∈ p) ?_ ?_⟩
  · cases path with
    | nil => contradiction
    | cons => simp
  · exact fun _ m => (path.closed m).elim id (fun e => e.symm ▸ rep)

theorem ForestMap.stop {F : ForestMap V} (path : Steps F.next s p x) (rep : x ∈ p) :
    F.next x = x := by
  have m := ((path.full rep (F.next x)).mpr path.visits.step)
  have t := (path.to_end m).closed (T := fun u => F.height u ≤ F.height (F.next x))
    (by exact Nat.le_refl _) (by
      intro v hv
      by_cases fixed : F.next v = v
      · rwa [fixed]
      · exact Nat.le_trans (Nat.le_of_lt (F.dec v fixed)) hv)
  by_contra h
  exact Nat.not_lt_of_le t (F.dec x h)

namespace Turns
variable {A : P.Turns} {F : ForestMap V} {l : List C} {c : C}

theorem Clean.walk (clean : A.Clean F s l) (path : Steps (A.front F l) s p x) :
    Steps F.next s p x :=
  path.change (fun v hv => by simp [front,clean v (path.seen hv)])

theorem Clean.clear (clean : A.Clean F s l) (a : Visits F.next s x) :
    P.trace l x = [] := by
  apply clean
  apply a.closed (T:=Visits (A.front F l) s) (Visits.self ..)
  intro v hv
  simpa [front,clean v hv] using hv.step

/-- A frozen vertex set is forward closed and has no remaining entries. -/
structure Frozen (P : Pieces V C) (F : ForestMap V) (l : List C) (D : V → Prop) : Prop where
  next : ∀ v, D v → D (F.next v)
  clear : ∀ v, D v → P.trace l v = []

variable {D : V → Prop}

theorem Frozen.drop (h : Frozen P F (c::l) D) : Frozen P F l D := by
  refine ⟨h.next,?_⟩
  intro v hv
  have k := h.clear v hv
  by_cases a : P.hits c v
  · simp [a] at k
  · rwa [P.no a] at k

theorem Frozen.save (h : Frozen P F l D) (clean : A.Clean F s l) :
    Frozen P F l (fun v => D v ∨ Visits F.next s v) :=
  ⟨fun v e => e.imp (h.next v) Visits.step,fun v e =>
    e.elim (h.clear v) clean.clear⟩

theorem Frozen.away (h : Frozen P F (c::l) D)
    (path : Steps (A.front F (c::l)) s p x) (hit : P.hits c x) :
    ∀ v ∈ p, ¬ D v := by
  intro v hv hD
  have hx := (path.to_end hv).closed hD (by
    intro u hu
    simp [front,h.clear u hu,h.next u hu])
  simpa [hit] using h.clear x hx

def read (P : Pieces V C) (l : List C) (p : List V) :=
  p.map (fun v => (v,(P.trace l v).head?))

def active (D : V → Prop) (d : List V) := d.filter (fun v => decide (¬ D v))

def Pending (A : P.Turns) (F : ForestMap V) (ss : List V) (l : List C) (p : List V)
    (D : V → Prop) : Prop :=
  p.Nodup ∧ (∀ v ∈ p, ¬ D v) ∧
  match ss with
  | [] => p = []
  | s::_ => ∃ x, Steps (A.front F l) s p x ∧ x ∉ p

theorem empty_pending (A : P.Turns) (F : ForestMap V) (ss : List V) (l : List C)
    (D : V → Prop) : A.Pending F ss l [] D := by
  refine ⟨by simp,by simp,?_⟩
  cases ss with
  | nil => rfl
  | cons v vs => exact ⟨v,.nil _,by simp⟩

/-- Replaying a list of pieces with a waiting prefix. The new draws in
each segment are d, never the old waiting prefix. -/
inductive Travel (A : P.Turns) (F : ForestMap V) :
    (V → Prop) → List V → List C → List V → List (V × Option C) → Prop
  | done {D : V → Prop} : (∀ v, D v) → Travel A F D [] [] [] []
  | save {D : V → Prop} {s : V} {ss : List V} {l : List C} {p d : List V} {x : V} {out : List (V × Option C)} :
      A.Clean F s l → Steps (A.front F l) s (p++d) x →
      (p++d).Nodup → x ∈ p++d → (∀ v ∈ p, ¬ D v) →
      Travel A F (fun v => D v ∨ Visits F.next s v) ss l [] out →
      Travel A F D (s::ss) l p (read P l (active D d) ++ out)
  | erase {D : V → Prop} {s : V} {ss : List V} {c : C} {l : List C} {p d u : List V} {y : V} {t : List V} {out : List (V × Option C)} :
      A.Seen F s (c::l) c → Steps (A.front F (c::l)) s (p++d) y →
      (p++d).Nodup → p++d = u ++ y::t →
      Steps (A.next c) y (y::t) y → (∀ z, z ∈ y::t ↔ P.hits c z) →
      (∀ z ∈ u, P.trace (c::l) z = P.trace l z) →
      Travel A F D (s::ss) l u out →
      Travel A F D (s::ss) (c::l) p (read P (c::l) d ++ out)

theorem Travel.record {ss out} (h : A.Travel F D ss l p out) : A.Record F ss l := by
  induction h with
  | done => exact .done
  | save clean _ _ _ _ _ ih => exact .finish clean ih
  | erase seen _ _ _ _ _ _ _ ih => exact .erase seen ih

theorem Record.expand {ss} (h : A.Record F ss l)
    (vertices : List V) (all : ∀ v, v ∈ vertices)
    (fr : Frozen P F l D) (cov : ∀ v, ¬ D v → v ∈ ss)
    (pending : A.Pending F ss l p D) : ∃ out, A.Travel F D ss l p out := by
  induction h generalizing p D with
  | done =>
    have e : p = [] := pending.2.2
    subst p
    exact ⟨[],.done (fun v => by by_contra h; simpa using cov v h)⟩
  | @finish s ss l clean _ ih =>
    obtain ⟨nd,free,x,path,hx⟩ := pending
    obtain ⟨d,y,a,b,k⟩ := path.extend vertices all nd hx
    obtain ⟨out,ho⟩ := ih (fr.save clean) (by
      intro v hv
      rcases List.mem_cons.mp (cov v (fun e => hv (.inl e))) with rfl|m
      · exact (hv (.inr (.self ..))).elim
      · exact m) (empty_pending ..)
    exact ⟨_,.save clean a b k free ho⟩
  | @erase s ss c l seen _ ih =>
    obtain ⟨nd,_,x,path,hx⟩ := pending
    obtain ⟨d,u,t,y,e,b,a,hu,fresh,ht,supp,keep⟩ :=
      extend_to_erase vertices all seen path hx nd
    have nd' := (List.nodup_append.mp (e ▸ b : (u ++ y::t).Nodup)).1
    have away := fr.away a ((supp y).mp (by simp))
    have free (v) (hv : v ∈ u) : ¬ D v := away v (by rw [e]; simp [hv])
    obtain ⟨out,ho⟩ := ih fr.drop cov (p:=u) ⟨nd',free,y,hu,fresh⟩
    exact ⟨_,.erase seen a b e ht supp keep ho⟩

end Turns
end
end Forest.Pieces
