import Blocks
import Runs

namespace Forest.Pieces.Turns
noncomputable section
open Classical
variable {V C J B : Type} {P : Pieces V C} {A : P.Turns} {F : ForestMap V}
  {D : V → Prop} {ss p : List V} {l : List C} {tip : Option V}
  {S : Spelling V C J} {w w' : List (V × J)}

theorem Blocks.unique (h : A.Blocks F S D ss l p tip w)
    (k : A.Blocks F S D ss l p tip w') : w = w' := by
  induction h generalizing w' with
  | done => cases k; rfl
  | @save D s ss l p d tip x rest _ path nd rep _ tail ih =>
    obtain ⟨_,clean⟩ := lift_save (A:=A) path rep (fun z hz => tail.avoid z (.inr hz))
    cases k with
    | save _ b n m _ k =>
      have eq := (path.unique b rep m nd n).1
      rw [eq, ih k]
    | @erase _ _ _ c _ _ _ _ _ y _ _ _ n e loop supp _ k =>
      have seen := (lift_erase (k.lift.1 s ss y rfl rfl) n e loop supp).2.1
      exact (not_clean seen clean).elim
  | @erase D s ss c l p d u tip y t rest _ n e loop supp _ tail ih =>
    obtain ⟨a,seen,_⟩ := lift_erase (tail.lift.1 s ss y rfl rfl) n e loop supp
    cases k with
    | save _ b _ m _ k =>
      have clean := (lift_save (A:=A) b m (fun z hz => k.avoid z (.inr hz))).2
      exact (not_clean seen clean).elim
    | @erase _ _ _ _ _ _ d' u' _ y' t' _ _ n' e' loop' supp' _ k =>
      have b := (lift_erase (k.lift.1 s ss y' rfl rfl) n' e' loop' supp').1
      obtain ⟨eq,rfl⟩ := a.unique b (by rw [e]; simp) (by rw [e']; simp) n n'
      have hu : y ∉ u := fun h =>
        (List.nodup_append.mp (e ▸ n : (u++y::t).Nodup)).2.2 _ h y (by simp) rfl
      have hv : y ∉ u' := fun h =>
        (List.nodup_append.mp (e' ▸ n' : (u'++y::t').Nodup)).2.2 _ h y (by simp) rfl
      have eall := e.symm.trans (eq.trans e')
      have := before hu hv eall
      subst u'
      have := (List.cons.inj (List.append_cancel_left eall)).2
      subst t'
      rw [ih k]

theorem Record.spell (S : Spelling V C J) (h : A.Record F ss l)
    (vertices : List V) (all : ∀ v, v ∈ vertices)
    (fr : Frozen P F l D) (cov : ∀ v, ¬ D v → v ∈ ss)
    (pending : A.Pending F ss l p D) (arr : A.Arrival F ss l p tip)
    (endTip : ss = [] → tip = none) : ∃ w, A.Blocks F S D ss l p tip w := by
  induction h generalizing p D tip with
  | done =>
    have e : p = [] := pending.2.2
    have := endTip rfl
    subst p; subst tip
    exact ⟨[],.done (fun v => by by_contra h; simpa using cov v h)⟩
  | @finish s ss l clean _ ih =>
    obtain ⟨nd,free,x,path,hx⟩ := pending
    obtain ⟨d,y,a,b,k⟩ := path.extend vertices all nd hx
    have st := extend_starts (tip:=tip) path hx a k
      (fun z e => Steps_end_eq path (arr s ss z rfl e))
    obtain ⟨out,ho⟩ := ih (tip:=none) (fr.save clean) (by
      intro v hv
      rcases List.mem_cons.mp (cov v (fun e => hv (.inl e))) with rfl|m
      · exact (hv (.inr (.self ..))).elim
      · exact m) (empty_pending ..) (by simp [Arrival]) (fun _ => rfl)
    exact ⟨_,.save st (clean.walk a) b k free ho⟩
  | @erase s ss c l seen _ ih =>
    obtain ⟨nd,_,x,path,hx⟩ := pending
    obtain ⟨d,u,t,y,e,b,a,hu,fresh,ht,supp,_⟩ :=
      extend_to_erase vertices all seen path hx nd
    have nd' := (List.nodup_append.mp (e ▸ b : (u ++ y::t).Nodup)).1
    have away := fr.away a ((supp y).mp (by simp))
    have free (v) (hv : v ∈ u) : ¬ D v := away v (by rw [e]; simp [hv])
    have st := extend_starts (tip:=tip) path hx a (by rw [e]; simp)
      (fun z g => Steps_end_eq path (arr s ss z rfl g))
    obtain ⟨out,ho⟩ := ih (tip:=some y) fr.drop cov (p:=u) ⟨nd',free,y,hu,fresh⟩
      (by rintro z t v he hv; cases he; cases hv; exact hu) (by simp)
    exact ⟨_,.erase st b e ht supp away ho⟩

variable (A : P.Turns) (G : B → ForestMap V) (R : B → Spelling V C J)
  (ss : List V) (D : V → Prop)

/-- A locally certified history records its output, erasure sequence
and chronological instructions. No heap order or queues occur in its rules. -/
structure StackRun where
  output : B
  log : List C
  raw : List (V × J)
  history : A.Blocks (G output) (R output) D ss log [] none raw

variable {A G R ss D}

def StackRun.tag (r : A.StackRun G R ss D) : A.Run G ss D where
  output := r.output
  log := r.log
  tape := r.history.lift.2.choose
  allowed := r.history.avoid
  history := r.history.lift.2.choose_spec.1

theorem StackRun.sites (r : A.StackRun G R ss D) :
    r.raw.map Prod.fst = r.tag.tape.map Prod.fst := r.history.lift.2.choose_spec.2

theorem StackRun.injective :
    Function.Injective (StackRun.tag (A:=A) (G:=G) (R:=R) (ss:=ss) (D:=D)) := by
  rintro ⟨b,l,w,h⟩ ⟨b',l',w',k⟩ e
  have eb : b = b' := congrArg Run.output e
  have el : l = l' := congrArg Run.log e
  subst b'; subst l'
  have := h.unique k
  subst w'
  rfl

theorem StackRun.surjective (all : ∀ v, v ∈ ss)
    (closed : ∀ b v, D v → D ((G b).next v)) :
    Function.Surjective (StackRun.tag (A:=A) (G:=G) (R:=R) (ss:=ss) (D:=D)) := by
  intro r
  obtain ⟨w,h⟩ := r.history.record.spell (R r.output) ss all
    ⟨closed r.output,r.allowed⟩ (fun v _ => all v) (empty_pending ..)
    (tip:=none) (by simp [Arrival]) (fun _ => rfl)
  exact ⟨⟨r.output,r.log,w,h⟩,Run.injective rfl⟩

def tagEquiv (A : P.Turns) (G : B → ForestMap V) (R : B → Spelling V C J)
    (ss : List V) (D : V → Prop) (all : ∀ v, v ∈ ss)
    (closed : ∀ b v, D v → D ((G b).next v)) :
    A.StackRun G R ss D ≃ A.Run G ss D :=
  Equiv.ofBijective StackRun.tag ⟨StackRun.injective,StackRun.surjective all closed⟩

def stackEquiv (A : P.Turns) (G : B → ForestMap V) (R : B → Spelling V C J)
    (ss : List V) (D : V → Prop) (all : ∀ v, v ∈ ss)
    (closed : ∀ b v, D v → D ((G b).next v)) :
    A.StackRun G R ss D ≃ B × P.Allowed D :=
  (tagEquiv A G R ss D all closed).trans (runEquiv A G ss D all closed)

theorem stackEquiv_apply (r : A.StackRun G R ss D)
    (all : ∀ v, v ∈ ss) (closed : ∀ b v, D v → D ((G b).next v)) :
    stackEquiv A G R ss D all closed r =
      (r.output,⟨P.heap r.log,r.history.avoid⟩) := rfl

end
end Forest.Pieces.Turns
