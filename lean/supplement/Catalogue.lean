import Identification

/-! Static catalogue hypotheses. Chain and Plan contain only graph
incidences, simple paths and earlier finished sets. They never mention
machine execution, acceptance, probabilities or heaps. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {F : ForestMap V} {par : V → Option E}
    {D : V → Prop} {s x y : V} {ss p d : List V} {tip : Option V}
    {w u : Tape V E} {rank : V → Nat} {l : List C} {a b : Live V}

inductive Chain (N : Network V E) : V → Tape V E → V → Prop
  | nil (s : V) : Chain N s [] s
  | cons {s x y : V} {e : E} {w : Tape V E} :
      N.other s e = some x → Chain N x w y → Chain N s ((s,some e)::w) y

theorem Chain.append (h : N.Chain s u x) (g : N.Chain x w y) : N.Chain s (u++w) y := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem Grow.chain (h : N.Grow a w b) : N.Chain a.tip w b.tip := by
  induction h with
  | nil => exact .nil _
  | cons e _ _ _ _ ih => exact .cons e ih

def Fits (par : V → Option E) (w : Tape V E) := ∀ j ∈ w, par j.1 = j.2

theorem Fits.left (h : Fits par (u++w)) : Fits par u :=
  fun j hj => h j (List.mem_append_left _ hj)
theorem Fits.right (h : Fits par (u++w)) : Fits par w :=
  fun j hj => h j (List.mem_append_right _ hj)

theorem Fits.spelled (h : Fits par w) : Network.spelled par (w.map Prod.fst) = w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have e := h j (by simp)
    have k := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change (j.1,par j.1) :: Network.spelled par (w.map Prod.fst) = _
    rw [k,e]

theorem Chain.follow (edges : N.ParentEdges F par) (h : N.Chain s w y)
    (matchWord : Fits par w) : Steps F.next s (w.map Prod.fst) y := by
  induction h with
  | nil => exact .nil _
  | @cons s x y e w edge _ ih =>
    have a : par s = some e := matchWord (s,some e) (by simp)
    have ne : F.next s ≠ s := fun h => by rw [(edges s).1 h] at a; contradiction
    obtain ⟨j,b,r⟩ := (edges s).2 ne
    have := Option.some.inj (a.symm.trans b)
    subst j
    have hx := Option.some.inj (edge.symm.trans r)
    apply Steps.cons
    rw [← hx]
    exact ih (fun v hv => matchWord v (List.mem_cons_of_mem _ hv))

inductive Plan (N : Network V E) : (V → Prop) → List V → Tape V E → Prop
  | done {D : V → Prop} : Plan N D [] []
  | skip {D : V → Prop} {s : V} {ss : List V} {w : Tape V E} :
      D s → Plan N D ss w → Plan N D (s::ss) w
  | stop {D : V → Prop} {s : V} {ss : List V} {w : Tape V E} :
      ¬D s → Plan N (fun v => D v ∨ v = s) ss w →
      Plan N D (s::ss) ((s,none)::w)
  | attach {D : V → Prop} {s y : V} {ss : List V} {w u : Tape V E} :
      N.Chain s u y → u ≠ [] → (u.map Prod.fst).Nodup →
      (∀ v ∈ u.map Prod.fst, ¬D v) → D y →
      Plan N (fun v => D v ∨ v ∈ u.map Prod.fst) ss w →
      Plan N D (s::ss) (u++w)

/-- Each oriented acyclic output is indexed. A plan builds it by
attaching disjoint fresh paths to previously built components. -/
def AllForests {B : Type} (N : Network V E) (D : V → Prop) (ss : List V)
    (assign : B → V → Option E) :=
  ∀ w, N.Plan D ss w → ∃ b, Fits (assign b) w

def HasPiece (L : A.Letters E) (y : V) (t : List V) (w : Tape V E) :=
  ∃ c, Steps (A.next c) y (y::t) y ∧
    (∀ z, z ∈ y::t ↔ P.hits c z) ∧ L.cycle c y t = w

structure AllPieces (N : Network V E) (L : A.Letters E) : Prop where
  ordinary : ∀ y t w, N.Chain y w y → w.map Prod.fst = y::t →
    (y::t).Nodup → HasPiece L y t w
  dimer : ∀ y z e, N.other y e = some z →
    HasPiece L y [z] [(y,some e),(z,none)]

def Build (N : Network V E) (L : A.Letters E) (D : V → Prop) (ss p : List V)
    (tip : Option V) (w : Tape V E) :=
  ∃ saved l, N.Plan D ss saved ∧ ∀ (F : ForestMap V) par (rank : V → Nat),
    N.ParentEdges F par → Ordered F rank D ss → Fits par saved →
      A.Blocks F (L.spelling par) D ss l p tip w

theorem Build.unpush (h : N.Build L D (s::ss) (p++[x]) (some y) w) :
    N.Build L D (s::ss) p (some x) w := by
  obtain ⟨a,l,plan,g⟩ := h
  refine ⟨a,l,plan,fun F f rank edge ord fit => ?_⟩
  cases g F f rank edge ord fit with
  | @save _ _ _ _ _ d _ _ _ _ path nd rep free tail =>
    have e : (p++[x])++d = p++x::d := by simp
    rw [e] at path nd rep ⊢
    exact .save ⟨by simp,by simp⟩ path nd rep (fun v hv => free v (by simp [hv])) tail
  | @erase _ _ _ _ _ _ d _ _ _ _ _ _ nd eq loop supp free tail =>
    have e : (p++[x])++d = p++x::d := by simp
    rw [e] at nd eq free
    exact .erase ⟨by simp,by simp⟩ nd eq loop supp free tail

theorem Build.start (h : N.Build L D (s::ss) [] (some s) w) :
    N.Build L D (s::ss) [] none w := by
  obtain ⟨a,l,plan,g⟩ := h
  refine ⟨a,l,plan,fun F f rank edge ord fit => ?_⟩
  cases g F f rank edge ord fit with
  | save st path nd rep free tail =>
    exact .save ⟨st.1,by simp⟩ path nd rep free tail
  | erase st nd eq loop supp free tail =>
    exact .erase ⟨st.1,by simp⟩ nd eq loop supp free tail

end
end Forest.Network
