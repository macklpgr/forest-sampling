import Queue

/-! Cutting the heap immediately after its first visit to a given vertex.
Only the predecessors of that occurrence are included in the cut. -/
namespace Forest.Pieces
noncomputable section
open Classical
variable {V C : Type} {P : Pieces V C}

/-- A pyramid with its tip at v is the down-set of a single piece
meeting v. No other piece in the pyramid meets v. -/
inductive Tip (P : Pieces V C) (v : V) : List C → Prop
| last {c} : P.hits c v → Tip P v [c]
| before {c l} : ¬ P.hits c v → (∃ u, P.hits c u ∧ P.trace l u ≠ []) →
    Tip P v l → Tip P v (c::l)

variable {v : V}

theorem Tip.one {l} (h : P.Tip v l) : (P.trace l v).length = 1 := by
  induction h with
  | last hit => simp [hit]
  | before miss _ _ ih => simpa [miss] using ih

theorem commute {c : C} {l : List C} (avoid : ∀ x, P.hits c x → P.trace l x = [])
    (r : List C) : P.Same (c::(l++r)) (l++c::r) := by
  intro x
  by_cases hit : P.hits c x
  · simp [hit,avoid x hit]
  · simp [hit]

theorem split_tip (l : List C) (h : P.trace l v ≠ []) :
    ∃ a b, P.Tip v a ∧ P.Same l (a++b) := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    by_cases hv : P.hits c v
    · exact ⟨[c],l,.last hv,fun _ => rfl⟩
    obtain ⟨a,b,ha,hb⟩ := ih (by simpa [hv] using h)
    by_cases touch : ∃ x, P.hits c x ∧ P.trace a x ≠ []
    · exact ⟨c::a,b,.before hv touch ha,hb.prepend c⟩
    push Not at touch
    exact ⟨a,c::b,ha,fun x => (hb.prepend c x).trans (commute touch b x)⟩

def Below (P : Pieces V C) (a x : List C) := ∀ u, ∃ l, P.trace x u = P.trace a u ++ l

theorem Below.empty {a b} (h : P.Below a b) {u} (e : P.trace b u = []) :
    P.trace a u = [] := by
  obtain ⟨l,hl⟩ := h u
  rw [e] at hl
  exact (List.append_eq_nil_iff.mp hl.symm).1

theorem Below.same {a b} (h : P.Below a b) (g : P.Below b a) : P.Same a b := by
  intro u
  obtain ⟨l,hl⟩ := h u
  obtain ⟨r,hr⟩ := g u
  have len1 := congrArg List.length hl
  have len2 := congrArg List.length hr
  simp only [List.length_append] at len1 len2
  have z : l.length = 0 := by omega
  simpa [List.length_eq_zero_iff.mp z] using hl.symm

/-- Every cut meeting v contains its first pyramid. -/
theorem Tip.least {a x b y} (ha : P.Tip v a) (hx : P.trace x v ≠ [])
    (h : P.Same (a++b) (x++y)) : P.Below a x := by
  induction ha generalizing x y with
  | @last c hcv =>
    have cm : c ∈ x := by
      have e := h v
      simp [hcv] at e
      cases te : P.trace x v with
      | nil => exact (hx te).elim
      | cons d r =>
        rw [te] at e
        have d : c ∈ P.trace x v := by simp at e; simp [te,e.1]
        exact (P.mem.mp d).1
    intro u
    by_cases hu : P.hits c u
    · have e := h u
      simp [hu] at e
      have m : c ∈ P.trace x u := P.mem.mpr ⟨cm,hu⟩
      cases te : P.trace x u with
      | nil => simp [te] at m
      | cons d r => rw [te] at e; simp at e; exact ⟨r,by rw [P.yes hu,e.1]; rfl⟩
    · exact ⟨P.trace x u,by simp [hu]⟩
  | @before c a miss touch _ ih =>
    by_cases cm : c ∈ x
    · have ready : P.Ready x c := by
        intro u hu
        have e := h u
        simp [hu] at e
        have m : c ∈ P.trace x u := P.mem.mpr ⟨cm,hu⟩
        cases te : P.trace x u with
        | nil => simp [te] at m
        | cons d r => rw [te] at e; simp at e; exact congrArg some e.1.symm
      obtain ⟨r,hr⟩ := ready.extract
      have eq : P.Same (a++b) (r++y) := by
        intro u
        have e := h u
        by_cases hu : P.hits c u <;> simpa [hr.same u,hu] using e
      have nz : P.trace r v ≠ [] := by simpa [hr.same v,miss] using hx
      intro u
      obtain ⟨l,hl⟩ := ih nz eq u
      exact ⟨l,by by_cases hu : P.hits c u <;> simp [hr.same u,hu,hl]⟩
    · have disj : ∀ u, P.hits c u → P.trace x u = [] := by
        intro u hu
        have e := h u
        simp [hu] at e
        cases te : P.trace x u with
        | nil => rfl
        | cons d r =>
          rw [te] at e
          simp at e
          exfalso
          apply cm
          have m : c ∈ P.trace x u := by simp [te,e.1]
          exact (P.mem.mp m).1
      have ready : P.Ready y c := by
        intro u hu
        have e := h u
        simp [hu,disj u hu] at e
        rw [← e]
        rfl
      obtain ⟨r,hr⟩ := ready.extract
      have eq : P.Same (a++b) (x++r) := by
        intro u
        have e := h u
        by_cases hu : P.hits c u
        · simpa [hr.same u,hu,disj u hu] using e
        · simpa [hr.same u,hu] using e
      obtain ⟨u,hu,ne⟩ := touch
      exact (ne ((ih hx eq).empty (disj u hu))).elim

theorem Tip.unique {a x b y} (ha : P.Tip v a) (hx : P.Tip v x)
    (h : P.Same (a++b) (x++y)) : P.Same a x ∧ P.Same b y := by
  have nz {l} (u : P.Tip v l) : P.trace l v ≠ [] := by
    intro e
    have f := u.one
    simp [e] at f
  have g := (ha.least (nz hx) h).same (hx.least (nz ha) (fun u => (h u).symm))
  refine ⟨g,?_⟩
  intro u
  simpa [g u] using h u

def Height (P : Pieces V C) (v : V) (n : Nat) :=
  {H : P.Heap // (H.queue v).length = n}

def Pyramid (P : Pieces V C) (v : V) :=
  {H : P.Heap // ∃ a, P.Tip v a ∧ P.heap a = H}

def joinCut (P : Pieces V C) (v : V) (n : Nat) :
    P.Pyramid v × P.Height v n → P.Height v (n+1) := fun z =>
  ⟨P.heap (z.1.val.word ++ z.2.val.word), by
    obtain ⟨l,h,e⟩ := z.1.property
    change (P.trace _ _).length = _
    rw [append, Heap.word_trace, Heap.word_trace,List.length_append,z.2.property,← e]
    change (P.trace l v).length + n = n+1
    rw [h.one,Nat.add_comm]⟩

theorem joinCut_eq {n} (a : P.Pyramid v) (b : P.Height v n) {l}
    (e : P.heap l = a.val) :
    (P.joinCut v n (a,b)).val = P.heap (l ++ b.val.word) := by
  apply eq_iff.mpr
  apply Same.join _ (fun _ => rfl)
  exact eq_iff.mp ((Heap.pack a.val).trans e.symm)

theorem cut_bijective (P : Pieces V C) (v : V) (n : Nat) :
    Function.Bijective (P.joinCut v n) := by
  constructor
  · rintro ⟨a,b⟩ ⟨x,y⟩ e
    obtain ⟨l,hl,el⟩ := a.property
    obtain ⟨r,hr,er⟩ := x.property
    have et := congrArg Subtype.val e
    rw [joinCut_eq a b el,joinCut_eq x y er] at et
    obtain ⟨u,t⟩ := hl.unique hr (eq_iff.mp et)
    exact Prod.ext (Subtype.ext (el.symm.trans ((eq_iff.mpr u).trans er)))
      (Subtype.ext (by simpa using eq_iff.mpr t))
  · intro t
    have ht : (P.trace t.val.word v).length = n+1 := by rw [Heap.word_trace,t.property]
    obtain ⟨a,b,ha,hab⟩ := split_tip _ (by intro e; simp [e] at ht : P.trace t.val.word v ≠ [])
    let p : P.Pyramid v := ⟨P.heap a,a,ha,rfl⟩
    have hb : (P.trace b v).length = n := by
      rw [hab v,append,List.length_append,ha.one] at ht
      omega
    let q : P.Height v n := ⟨P.heap b,hb⟩
    refine ⟨(p,q),Subtype.ext ?_⟩
    rw [joinCut_eq p q (l:=a) rfl]
    have last : P.Same a a := fun _ => rfl
    have ew := eq_iff.mpr (last.join (P.word_same b))
    exact ew.trans ((eq_iff.mpr hab).symm.trans (Heap.pack _))

end
end Forest.Pieces
