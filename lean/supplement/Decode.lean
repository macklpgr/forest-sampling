import Cut
import Soundness

/-! An output decoder. Every live round has a unique first letter
which does not simply push a new vertex. Its successor state identifies
a save or identifies the surviving prefix of an erasure. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} [Fintype E] {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {F : ForestMap V} {par : V → Option E}
    {D : V → Prop} {s x : V} {ss p d : List V} {tip : Option V}
    {w : Tape V E} {rank : V → Nat} {l : List C}

def Chunk (L : A.Letters E) (c : C) (w : Tape V E) :=
  ∃ y t, (y::t).Nodup ∧ Steps (A.next c) y (y::t) y ∧
    (∀ z, z ∈ y::t ↔ P.hits c z) ∧ w = L.cycle c y t

def Named (L : A.Letters E) :=
  ∀ c d w, Chunk L c w → Chunk L d w → c = d

inductive Decoded (N : Network V E) (L : A.Letters E) (par : V → Option E) :
    (V → Prop) → List V → Tape V E → List C → Prop
  | done {D : V → Prop} : (∀ v, D v) → Decoded N L par D [] [] []
  | skip {D : V → Prop} {s : V} {ss : List V} {w : Tape V E} {l : List C} :
      D s → Decoded N L par D ss w l → Decoded N L par D (s::ss) w l
  | save {D U : V → Prop} {s : V} {ss : List V} {a b : Tape V E} {l : List C}
      (nd : ss.Nodup) (live : ¬ D s) :
      N.Cut (initial s ss D nd live) a (Live.boot U ss nd) →
      U = (fun v => D v ∨ v ∈ a.map Prod.fst) →
      spelled par (a.map Prod.fst) = a →
      Decoded N L par U ss b l → Decoded N L par D (s::ss) (a++b) l
  | erase {D : V → Prop} {s : V} {ss : List V} {a b h : Tape V E}
      {c : C} {l : List C} {r : Live V} (nd : ss.Nodup) (live : ¬ D s) :
      N.Cut (initial s ss D nd live) (a++h) (some r) → r.later = ss →
      r.wait.length = a.length → Chunk L c h →
      N.Grow (initial s ss D nd live) a r →
      Decoded N L par D (s::ss) (a++b) l →
      Decoded N L par D (s::ss) ((a++h)++b) (c::l)

omit [Fintype E] in
theorem labels_of_eq {f g : V → Option E} {a : List V}
    (e : spelled f a = spelled g a) : ∀ v ∈ a, f v = g v := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [spelled,List.map_cons,List.cons.injEq,Prod.mk.injEq,true_and] at e
    intro v h
    rcases List.mem_cons.mp h with rfl|m
    · exact e.1
    · exact ih e.2 v m

theorem Decoded.unique (names : Named L) (dec : N.Decoded L par D ss w l)
    {par' : V → Option E} {l' : List C} {w' : Tape V E}
    (alt : N.Decoded L par' D ss w' l') (eq : w = w') :
    l = l' ∧ ∀ v, ¬D v → par v = par' v := by
  induction dec generalizing w' l' with
  | done h =>
    cases alt
    exact ⟨rfl,fun v hv => (hv (h v)).elim⟩
  | skip old _ ih =>
    cases alt with
    | skip _ k => exact ih k eq
    | save _ live | erase _ live => exact (live old).elim
  | @save D U s ss a b l nd live cut update words _ ih =>
    cases alt with
    | skip old => exact (live old).elim
    | save _ _ cut' update' words' k =>
      obtain ⟨rfl,_,rfl⟩ := cut.unique cut' eq
      rw [← update] at update'
      subst_vars
      obtain ⟨el,matchLabels⟩ := ih k rfl
      refine ⟨el,fun v hv => ?_⟩
      by_cases m : v ∈ a.map Prod.fst
      · exact labels_of_eq (words.trans words'.symm) v m
      · exact matchLabels v (by simp [hv,m])
    | erase _ _ cut' later =>
      have h := boot_less (cut.unique cut' eq).2.1
      simp [later] at h
  | @erase D s ss a b h c l r nd live cut later len piece _ _ ih =>
    cases alt with
    | skip old => exact (live old).elim
    | save _ _ cut' =>
      have h := boot_less (cut'.unique cut eq.symm).2.1
      simp [later] at h
    | @erase _ _ _ a' b' h' c' l' r' _ _ cut' _ len' piece' _ k =>
      obtain ⟨word,er,rfl⟩ := cut.unique cut' eq
      have := Option.some.inj er
      subst r'
      have ea : a = a' := by
        have e := congrArg (List.take r.wait.length) word
        have left : (a++h).take r.wait.length = a := by rw [len,List.take_left]
        have right : (a'++h').take r.wait.length = a' := by rw [len',List.take_left]
        exact left.symm.trans (e.trans right)
      subst a'
      have eh := List.append_cancel_left word
      subst h'
      have ec := names _ _ _ piece piece'
      subst c'
      obtain ⟨el,ep⟩ := ih k rfl
      exact ⟨congrArg _ el,ep⟩

end
end Forest.Network
