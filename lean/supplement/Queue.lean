import Mathlib.Data.List.Basic

/-! A trace monoid whose pieces occupy subsets of the vertex set.
Equal queues are exactly commutation classes. -/
namespace Forest
noncomputable section
open Classical
variable {V C : Type}

structure Pieces (V C : Type) where
  hits : C → V → Prop
  live : ∀ c, ∃ v, hits c v

namespace Pieces
variable (P : Pieces V C)

def trace (l : List C) (v : V) := l.filter (fun c => decide (P.hits c v))

@[simp] theorem trace_nil (v : V) : P.trace [] v = [] := rfl

@[simp] theorem yes {c : C} {v : V} (h : P.hits c v) (l : List C) :
    P.trace (c :: l) v = c :: P.trace l v := by simp [trace, h]
@[simp] theorem no {c : C} {v : V} (h : ¬ P.hits c v) (l : List C) :
    P.trace (c :: l) v = P.trace l v := by simp [trace, h]
@[simp] theorem append (l r : List C) (v : V) :
    P.trace (l ++ r) v = P.trace l v ++ P.trace r v := by simp [trace]
@[simp] theorem mem {l : List C} {v : V} {c : C} :
    c ∈ P.trace l v ↔ c ∈ l ∧ P.hits c v := by simp [trace]

def Same (l r : List C) := ∀ v, P.trace l v = P.trace r v

def Apart (c d : C) := ∀ v, P.hits c v → ¬ P.hits d v

inductive Swap : List C → List C → Prop
| nil : Swap [] []
| cons (c : C) {x y} : Swap x y → Swap (c::x) (c::y)
| swap {c d : C} (l) : P.Apart c d → Swap (c::d::l) (d::c::l)
| trans {x y z} : Swap x y → Swap y z → Swap x z

variable {P}

theorem Swap.refl (l : List C) : P.Swap l l := by
  induction l with
  | nil => exact .nil
  | cons c _ ih => exact .cons c ih

theorem Swap.same {x y} (h : P.Swap x y) : P.Same x y := by
  induction h with
  | nil => exact fun _ => rfl
  | cons c _ ih =>
    intro v
    by_cases a : P.hits c v <;> simp [a, ih v]
  | @swap c d l h =>
    intro v
    by_cases a : P.hits c v
    · simp [a, h v a]
    · by_cases b : P.hits d v <;> simp [a,b]
  | trans _ _ hl hr => exact fun v => (hl v).trans (hr v)

theorem Swap.perm {x y} (h : P.Swap x y) : x.Perm y := by
  induction h with
  | nil => exact .nil
  | cons c _ ih => exact .cons c ih
  | swap => exact .swap _ _ _
  | trans _ _ hl hr => exact .trans hl hr

def Ready (P : Pieces V C) (l : List C) (c : C) :=
  ∀ v, P.hits c v → (P.trace l v).head? = some c

theorem Ready.extract {l : List C} {c : C} (h : P.Ready l c) :
    ∃ r, P.Swap l (c :: r) := by
  induction l with
  | nil =>
    obtain ⟨v,hv⟩ := P.live c
    simpa using h v hv
  | cons d l ih =>
    by_cases dc : d = c
    · subst d; exact ⟨l,.refl _⟩
    have sep : P.Apart d c := by
      intro v hd hc
      have e := h v hc
      simp [hd,dc] at e
    obtain ⟨r,hr⟩ := ih (by
      intro v hc
      have nd : ¬ P.hits d v := fun hd => sep v hd hc
      simpa [nd] using h v hc)
    exact ⟨d::r, .trans (.cons d hr) (.swap r sep)⟩

theorem Same.swap {x y : List C} (h : P.Same x y) : P.Swap x y := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => exact .nil
    | cons c x =>
      obtain ⟨v,hv⟩ := P.live c
      simpa [hv] using h v
  | cons c y ih =>
    have first : P.Ready x c := by
      intro v hv
      rw [h v, P.yes hv]
      rfl
    obtain ⟨r,hr⟩ := first.extract
    apply hr.trans
    apply Swap.cons
    apply ih
    intro v
    have eq := (hr.same v).symm.trans (h v)
    by_cases hv : P.hits c v <;> simpa [hv] using eq

theorem Same.mem_iff {x y : List C} (h : P.Same x y) {c : C} : c ∈ x ↔ c ∈ y :=
  h.swap.perm.mem_iff

theorem Same.prepend {x y : List C} (h : P.Same x y) (c : C) :
    P.Same (c::x) (c::y) := (Swap.cons c h.swap).same

theorem Same.join {x y u v : List C} (h : P.Same x y) (k : P.Same u v) :
    P.Same (x++u) (y++v) := by intro z; simp [h z,k z]

theorem Same.cancel {x y u : List C} (h : P.Same (u++x) (u++y)) : P.Same x y := by
  intro z
  simpa using h z

structure Heap (P : Pieces V C) where
  queue : V → List C
  rep : ∃ l, P.trace l = queue

def heap (P : Pieces V C) (l : List C) : P.Heap := ⟨P.trace l,l,rfl⟩

def Heap.word (H : P.Heap) := H.rep.choose

@[simp] theorem Heap.word_trace (H : P.Heap) (v : V) :
    P.trace H.word v = H.queue v := congrFun H.rep.choose_spec v

@[simp] theorem Heap.pack (H : P.Heap) : P.heap H.word = H := by
  obtain ⟨q,h⟩ := H
  simp only [heap, word]
  congr 1
  exact h.choose_spec

theorem eq_iff {l r : List C} : P.heap l = P.heap r ↔ P.Same l r := by
  constructor
  · exact fun h v => congrArg (fun H => H.queue v) h
  · intro h
    have he := funext h
    simp [heap, he]

theorem word_same (P : Pieces V C) (l : List C) : P.Same (P.heap l).word l :=
  eq_iff.mp (Heap.pack _)

end Pieces
end
end Forest
