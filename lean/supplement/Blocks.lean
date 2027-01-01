import Tape

/-! Local stack certificates. Unlike Travel, no rule here reads a queue
or uses a front pointer. A closing block is inserted after the waiting
prefix of the next state, so earlier instructions are not redrawn. -/
namespace Forest.Pieces.Turns
noncomputable section
open Classical
variable {V C J : Type} {P : Pieces V C} {A : P.Turns} {F : ForestMap V}
  {D : V → Prop} {ss p : List V} {l : List C} {c : C}
  {s x y : V} {tip : Option V} {w : List (V × J)}

structure Spelling (V C J : Type) where
  final : V → J
  cycle : C → V → List V → List (V × J)
  tails : ∀ c y t, (cycle c y t).map Prod.fst = y::t

def insertCycle (n : Nat) (chunk rest : List (V × J)) :=
  rest.take n ++ chunk ++ rest.drop n

/-- The head of d is the current tip. A fresh round has no prescribed
arrival. Include a frozen suffix silently when saving a path. -/
def Starts (tip : Option V) (d : List V) := d ≠ [] ∧ ∀ z, tip = some z → d.head? = some z

theorem Steps_start {f : V → V} {d : List V} (a : Steps f s (p++d) x)
    (h : Starts (some y) d) : Steps f s p y := by
  obtain ⟨z,b,k⟩ := a.divide
  cases d with
  | nil => exact (h.1 rfl).elim
  | cons v d =>
    have := k.same_start.trans (Option.some.inj (h.2 y rfl))
    rwa [← this]

theorem Steps_end_eq {f : V → V} (a : Steps f s p x) (b : Steps f s p y) : x = y := by
  induction a with
  | nil => cases b; rfl
  | cons _ ih => cases b with | cons k => exact ih k

theorem extend_starts {f : V → V} {d : List V}
    (a : Steps f s p x) (hx : x ∉ p) (b : Steps f s (p++d) y) (r : y ∈ p++d)
    (ok : ∀ z, tip = some z → x = z) : Starts tip d := by
  obtain ⟨u,h,k⟩ := b.divide
  have eq := Steps_end_eq a h
  subst u
  cases d with
  | nil =>
    cases k
    exact (hx (by simpa using r)).elim
  | cons v d =>
    refine ⟨by simp,fun z hz => ?_⟩
    exact congrArg some (k.same_start.symm.trans (ok z hz))

def newFinal (S : Spelling V C J) (D : V → Prop) (p : List V) :=
  (active D p).map (fun v => (v,S.final v))

inductive Blocks (A : P.Turns) (F : ForestMap V) (S : Spelling V C J) :
    (V → Prop) → List V → List C → List V → Option V → List (V × J) → Prop
  | done {D : V → Prop} : (∀ v, D v) → Blocks A F S D [] [] [] none []
  | save {D : V → Prop} {s : V} {ss : List V} {l : List C}
      {p d : List V} {tip : Option V} {x : V} {rest : List (V × J)} :
      Starts tip d → Steps F.next s (p++d) x →
      (p++d).Nodup → x ∈ p++d → (∀ v ∈ p, ¬ D v) →
      Blocks A F S (fun v => D v ∨ Visits F.next s v) ss l [] none rest →
      Blocks A F S D (s::ss) l p tip (newFinal S D (p++d) ++ rest)
  | erase {D : V → Prop} {s : V} {ss : List V} {c : C} {l : List C}
      {p d u : List V} {tip : Option V} {y : V} {t : List V} {rest : List (V × J)} :
      Starts tip d → (p++d).Nodup → p++d = u ++ y::t →
      Steps (A.next c) y (y::t) y → (∀ z, z ∈ y::t ↔ P.hits c z) →
      (∀ v ∈ p++d, ¬ D v) →
      Blocks A F S D (s::ss) l u (some y) rest →
      Blocks A F S D (s::ss) (c::l) p tip (insertCycle u.length (S.cycle c y t) rest)

variable {S : Spelling V C J}

/-- The finished set cannot occur in any remaining piece, proved
directly from the local rules. -/
theorem Blocks.avoid (h : A.Blocks F S D ss l p tip w) :
    ∀ v, D v → P.trace l v = [] := by
  induction h with
  | done => simp
  | save _ _ _ _ _ _ ih => exact fun v e => ih v (.inl e)
  | @erase _ _ _ c _ _ _ _ _ _ _ _ _ _ e _ supp free _ ih =>
    intro v hv
    have a : ¬ P.hits c v := fun hit =>
      free v (by rw [e]; exact List.mem_append_right _ ((supp v).mpr hit)) hv
    rw [P.no a,ih v hv]

/-- Convert a local save into a clean front-pointer walk. -/
theorem lift_save {d : List V} (path : Steps F.next s (p++d) x) (rep : x ∈ p++d)
    (clear : ∀ z, Visits F.next s z → P.trace l z = []) :
    Steps (A.front F l) s (p++d) x ∧ A.Clean F s l := by
  have a : Steps (A.front F l) s (p++d) x :=
    path.change (fun z hz => by simp [front,clear z (path.seen hz)])
  exact ⟨a,fun z hz => clear z (path.seen ((a.full rep z).mpr hz))⟩

theorem lift_erase {d u t : List V}
    (pref : Steps (A.front F l) s u y) (nd : (p++d).Nodup)
    (e : p++d = u ++ y::t) (loop : Steps (A.next c) y (y::t) y)
    (supp : ∀ z, z ∈ y::t ↔ P.hits c z) :
    Steps (A.front F (c::l)) s (p++d) y ∧ A.Seen F s (c::l) c ∧
      (∀ z ∈ u, P.trace (c::l) z = P.trace l z) := by
  have disj := (List.nodup_append.mp (e ▸ nd : (u++y::t).Nodup)).2.2
  have keep (z) (hz : z ∈ u) : P.trace (c::l) z = P.trace l z :=
    P.no (fun hc => disj z hz z ((supp z).mpr hc) rfl) _
  have a : Steps (A.front F (c::l)) s u y :=
    pref.change (fun z hz => by simp [front,keep z hz])
  refine ⟨?_,⟨y,a.visits,(supp y).mp (by simp)⟩,keep⟩
  rw [e]
  exact a.append (loop.change (fun z hz => by simp [front,(supp z).mp hz]))

def Arrival (A : P.Turns) (F : ForestMap V) (ss : List V)
    (l : List C) (p : List V) (tip : Option V) :=
  ∀ s tail y, ss = s::tail → tip = some y → Steps (A.front F l) s p y

/-- Reconstruction from local blocks, preserving the ordered list of
actual instruction sites. This is the direction from runs to queues. -/
theorem Blocks.lift (h : A.Blocks F S D ss l p tip w) :
    A.Arrival F ss l p tip ∧ ∃ out, A.Travel F D ss l p out ∧
      w.map Prod.fst = p ++ out.map Prod.fst := by
  induction h with
  | done all => exact ⟨by simp [Arrival],[],.done all,rfl⟩
  | @save D s ss l p d tip x rest st path nd rep free tail ih =>
    obtain ⟨a,clean⟩ := lift_save (A:=A) path rep (fun z hz => tail.avoid z (.inr hz))
    obtain ⟨out,b,e⟩ := ih.2
    refine ⟨?_,_,.save clean a nd rep free b,?_⟩
    · rintro z t y eq ht
      cases eq; subst tip
      exact Steps_start a st
    · have hp : active D p = p := List.filter_eq_self.mpr (by intro z hz; simpa using free z hz)
      have ap : active D (p++d) = p ++ active D d := by
        unfold active at *
        rw [List.filter_append,hp]
      simp [newFinal,ap,e,read,Function.comp_def]
  | @erase D s ss c l p d u tip y t rest st nd e loop supp _ _ ih =>
    obtain ⟨a,seen,keep⟩ := lift_erase (ih.1 s ss y rfl rfl) nd e loop supp
    obtain ⟨out,b,k⟩ := ih.2
    refine ⟨?_,_,.erase seen a nd e loop supp keep b,?_⟩
    · rintro z t x eq ht
      cases eq; subst tip
      exact Steps_start a st
    · simp only [insertCycle,List.map_append,List.map_take,List.map_drop,k,S.tails,
        List.take_left,List.drop_left]
      have r : (read P (c::l) d).map Prod.fst = d := by simp [read,Function.comp_def]
      rw [r,← List.append_assoc,e,List.append_assoc]

end
end Forest.Pieces.Turns
