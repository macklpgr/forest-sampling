import Tape
import Mathlib.Logic.Equiv.Prod

/-! The input mode is an initially frozen set D. Both the empty set and a
single frozen root are supported. -/
namespace Forest.Pieces
noncomputable section
open Classical
variable {V C B : Type} {P : Pieces V C}

def Allowed (P : Pieces V C) (D : V → Prop) :=
  {H : P.Heap // ∀ v, D v → H.queue v = []}

def allHeaps (P : Pieces V C) : P.Allowed (fun _ => False) ≃ P.Heap where
  toFun := Subtype.val
  invFun H := ⟨H,fun _ e => e.elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Turns
variable (A : P.Turns) (F : B → ForestMap V) (ss : List V) (D : V → Prop)

/-- A run keeps the labelled forest, chronological erasures and actual
tagged departures, including waiting arrows only when they were drawn. -/
structure Run where
  output : B
  log : List C
  tape : List (V × Option C)
  allowed : ∀ v, D v → P.trace log v = []
  history : A.Travel (F output) D ss log [] tape

variable {A F ss D}

def Run.forget (r : A.Run F ss D) : B × P.Allowed D :=
  (r.output,⟨P.heap r.log,r.allowed⟩)

theorem Run.injective : Function.Injective (Run.forget (A:=A) (F:=F) (ss:=ss) (D:=D)) := by
  rintro ⟨b,l,p,h,k⟩ ⟨b',l',p',h',k'⟩ eq
  have eb : b = b' := congrArg Prod.fst eq
  subst b'
  have e : P.heap l = P.heap l' := congrArg (fun z => z.2.val) eq
  have := k.record.unique k'.record (eq_iff.mp e)
  subst l'
  have := k.unique k'
  subst p'
  rfl

theorem Run.surjective (all : ∀ v, v ∈ ss)
    (closed : ∀ b v, D v → D ((F b).next v)) :
    Function.Surjective (Run.forget (A:=A) (F:=F) (ss:=ss) (D:=D)) := by
  rintro ⟨b,H,h⟩
  obtain ⟨l,rec',e⟩ := exists_record A (F b) ss H.word (fun _ _ v _ => all v)
  have ok (v : V) (hv : D v) : P.trace l v = [] := by
    rw [← e v,Heap.word_trace]; exact h v hv
  obtain ⟨t,k⟩ := rec'.expand ss all ⟨closed b,ok⟩ (fun v _ => all v) (empty_pending ..)
  refine ⟨⟨b,l,t,ok,k⟩,Prod.ext rfl (Subtype.ext ?_)⟩
  exact (eq_iff.mpr e).symm.trans H.pack

def runEquiv (A : P.Turns) (F : B → ForestMap V) (ss : List V) (D : V → Prop)
    (all : ∀ v, v ∈ ss) (closed : ∀ b v, D v → D ((F b).next v)) :
    A.Run F ss D ≃ B × P.Allowed D :=
  Equiv.ofBijective Run.forget ⟨Run.injective,Run.surjective all closed⟩

def fullEquiv (A : P.Turns) (F : B → ForestMap V) (ss : List V) (all : ∀ v, v ∈ ss) :
    A.Run F ss (fun _ => False) ≃ B × P.Heap :=
  (runEquiv A F ss _ all (fun _ _ h => h)).trans
    (Equiv.prodCongr (Equiv.refl _) (allHeaps P))

def Run.draws (r : A.Run F ss D) (v : V) := (marks v r.tape).length

theorem Run.draws_eq (r : A.Run F ss D) (v : V) :
    r.draws v = (P.trace r.log v).length + if D v then 0 else 1 := r.history.count v

theorem Run.full_draws (r : A.Run F ss (fun _ => False)) (v : V) :
    r.draws v = (P.trace r.log v).length + 1 := by simp [r.draws_eq]

end Turns
end
end Forest.Pieces
