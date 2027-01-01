import Queue
import Mathlib.Logic.Function.Iterate

/-! Compressed replay. Read front arrows (including waiting arrows), restart
after deleting one cycle, and only advance past a start once its orbit is clean. -/
namespace Forest.Pieces
noncomputable section
open Classical
variable {V C : Type} {P : Pieces V C}

def Visits (f : V → V) (s x : V) := ∃ n : Nat, f^[n] s = x

namespace Visits
variable {f : V → V} {s x y : V}

theorem self (f : V → V) (s : V) : Visits f s s := ⟨0,rfl⟩

theorem step (h : Visits f s x) : Visits f s (f x) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n+1,Function.iterate_succ_apply' ..⟩

theorem comparable (a : Visits f s x) (b : Visits f s y) :
    Visits f x y ∨ Visits f y x := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := b
  rcases Nat.le_total n m with h|h
  · left; exact ⟨m-n,by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · right; exact ⟨n-m,by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

theorem closed {T : V → Prop} (h : Visits f s x) (a : T s)
    (b : ∀ u, T u → T (f u)) : T x := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact a
  | succ n ih => rw [Function.iterate_succ_apply']; exact b _ ih
end Visits

/-- A label specifies a single directed cycle on its support. Parallel
edges and the ordinary and flagged variants may carry distinct labels. -/
structure Turns (P : Pieces V C) where
  next : C → V → V
  stay : ∀ c v, P.hits c v → P.hits c (next c v)
  around : ∀ c x y, P.hits c x → P.hits c y → Visits (next c) x y

/-- A pointer at its own vertex denotes a final stop. -/
structure ForestMap (V : Type) where
  next : V → V
  height : V → Nat
  dec : ∀ v, next v ≠ v → height (next v) < height v

namespace Turns
variable (A : P.Turns) (F : ForestMap V)

def front (l : List C) (v : V) : V :=
  match (P.trace l v).head? with
  | none => F.next v
  | some c => A.next c v

def Clean (s : V) (l : List C) :=
  ∀ v, Visits (A.front F l) s v → P.trace l v = []

def Seen (s : V) (l : List C) (c : C) :=
  ∃ v, Visits (A.front F l) s v ∧ P.hits c v

/-- A legal sequence of whole-cycle deletions. A start is retained
on erasure, and retired only when its entire front orbit is clean. -/
inductive Record : List V → List C → Prop
  | done : Record [] []
  | finish {s ss l} : A.Clean F s l → Record ss l → Record (s :: ss) l
  | erase {s ss c l} : A.Seen F s (c::l) c →
      Record (s::ss) l → Record (s::ss) (c::l)

variable {A F}

theorem front_eq {l r} (h : P.Same l r) : A.front F l = A.front F r := by
  funext v
  simp [front, h v]

theorem first {l : List C} {T : V → Prop}
    (h : ∃ v, T v ∧ P.trace l v ≠ []) :
    ∃ c, (∃ x, T x ∧ P.hits c x) ∧
      ∀ v, T v → P.hits c v → (P.trace l v).head? = some c := by
  induction l with
  | nil => simp at h
  | cons d l ih =>
    by_cases t : ∃ x, T x ∧ P.hits d x
    · exact ⟨d,t,fun v _ hv => by simp [hv]⟩
    have avoid : ∀ x, T x → ¬ P.hits d x := fun x a b => t ⟨x,a,b⟩
    obtain ⟨v,hv,he⟩ := h
    rw [P.no (avoid v hv)] at he
    obtain ⟨c,hc,hs⟩ := ih ⟨v,hv,he⟩
    exact ⟨c,hc,fun v ht ha => by rw [P.no (avoid v ht)]; exact hs v ht ha⟩

theorem exposed {s : V} {l : List C} (h : ¬ A.Clean F s l) :
    ∃ c, A.Seen F s l c ∧ P.Ready l c := by
  unfold Clean at h
  push Not at h
  obtain ⟨c,⟨x,hx,hc⟩,earliest⟩ := first h
  refine ⟨c,⟨x,hx,hc⟩,?_⟩
  intro v hv
  apply earliest v _ hv
  suffices ∀ u, Visits (A.next c) x u →
      P.hits c u ∧ Visits (A.front F l) s u from
    (this v (A.around c x v hc hv)).2
  intro u hu
  apply hu.closed (T := fun z => P.hits c z ∧ Visits (A.front F l) s z) ⟨hc,hx⟩
  intro z hz
  refine ⟨A.stay c z hz.1, ?_⟩
  have eq : A.front F l z = A.next c z := by
    simp [front,earliest z hz.2 hz.1]
  rw [← eq]
  exact hz.2.step

theorem unique_piece {s : V} {l : List C} {c d : C}
    (hc : A.Seen F s l c) (rc : P.Ready l c)
    (hd : A.Seen F s l d) (rd : P.Ready l d) : c = d := by
  obtain ⟨x,hx,mx⟩ := hc
  obtain ⟨y,hy,my⟩ := hd
  have trap (b : C) (rb : P.Ready l b) :
      ∀ z, P.hits b z → P.hits b (A.front F l z) := by
    intro z hz
    simpa [front,rb z hz] using A.stay b z hz
  rcases hx.comparable hy with h|h
  · exact Option.some.inj ((rc y (h.closed mx (trap c rc))).symm.trans (rd y my))
  · exact Option.some.inj ((rc x mx).symm.trans (rd x (h.closed my (trap d rd))))

theorem not_clean {s c l} (h : A.Seen F s (c :: l) c) :
    ¬ A.Clean F s (c :: l) := by
  obtain ⟨x,hx,hc⟩ := h
  intro bad
  simpa [hc] using bad x hx

theorem clean_iff {s l r} (eq : P.Same l r) :
    A.Clean F s l ↔ A.Clean F s r := by
  simp only [Clean, front_eq (A:=A) (F:=F) eq, show P.trace l = P.trace r from funext eq]

theorem Record.unique {ss : List V} {l r : List C}
    (h : A.Record F ss l) (k : A.Record F ss r) (he : P.Same l r) : l = r := by
  induction h generalizing r with
  | done => cases k; rfl
  | @finish s ss l clean _ ih =>
    cases k with
    | finish _ k => exact ih k he
    | erase h _ => exact (not_clean h ((clean_iff he).mp clean)).elim
  | @erase s ss c l seen _ ih =>
    cases k with
    | finish h _ => exact (not_clean seen ((clean_iff he).mpr h)).elim
    | @erase _ _ d m sd k =>
      have sd' : A.Seen F s (c::l) d := by
        unfold Seen; rw [front_eq he]; exact sd
      have e : c = d := unique_piece seen (fun v hv => by simp [hv]) sd'
        (fun v hv => by rw [he v,P.yes hv]; rfl)
      subst d
      exact congrArg (List.cons c) (ih k (by
        intro v
        by_cases hv : P.hits c v <;> simpa [hv] using he v))

def Covered (P : Pieces V C) (ss : List V) (l : List C) :=
  ∀ c ∈ l, ∀ v, P.hits c v → v ∈ ss

theorem exists_record (A : P.Turns) (F : ForestMap V) (ss : List V) (l : List C)
    (h : Covered P ss l) : ∃ r, A.Record F ss r ∧ P.Same l r := by
  induction n : ss.length + l.length using Nat.strongRecOn generalizing ss l with
  | ind n ih =>
    cases ss with
    | nil =>
      cases l with
      | nil => exact ⟨[],.done,fun _ => rfl⟩
      | cons c l =>
        obtain ⟨v,hv⟩ := P.live c
        simpa using h c (by simp) v hv
    | cons s ss =>
      by_cases clean : A.Clean F s l
      · have hs : Covered P ss l := by
          intro c hc v hv
          rcases List.mem_cons.mp (h c hc v hv) with rfl|e
          · have e := (P.mem).mpr ⟨hc,hv⟩
            rw [clean _ (Visits.self _ _)] at e
            contradiction
          · exact e
        obtain ⟨r,rr,er⟩ := ih (ss.length+l.length) (by simp at *; omega) ss l hs rfl
        exact ⟨r,.finish ((clean_iff er).mp clean) rr,er⟩
      · obtain ⟨c,sc,rc⟩ := exposed clean
        obtain ⟨u,hu⟩ := rc.extract
        have len := hu.perm.length_eq
        have hs : Covered P (s::ss) u := by
          intro b hb
          exact h b (hu.perm.mem_iff.mpr (List.mem_cons_of_mem _ hb))
        obtain ⟨r,rr,er⟩ := ih ((s::ss).length+u.length)
          (by simp only [List.length_cons] at *; omega) (s::ss) u hs rfl
        have rel : P.Same l (c::r) := fun v => (hu.same v).trans (er.prepend c v)
        exact ⟨c::r,.erase (by unfold Seen; rw [← front_eq rel]; exact sc) rr,rel⟩
end Turns
end
end Forest.Pieces
