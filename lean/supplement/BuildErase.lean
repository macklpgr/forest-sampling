import Catalogue

namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {D : V → Prop} {s x y : V}
    {ss p t u : List V} {w a b : Tape V E} {r q z : Live V}

theorem Grow.remove (g : N.Grow r a q) (h : N.Grow r (a++b) z) : N.Grow q b z := by
  induction g with
  | nil => exact h
  | @cons _ _ _ _ x e _ _ _ _ ih =>
    cases h with
    | @cons _ _ _ _ y f _ _ _ k =>
      have := Option.some.inj (e.symm.trans f)
      subst y
      exact ih k

theorem Grow.chop (g : N.Grow r w z) (empty : r.wait = [])
    (eq : z.wait = u++y::t) :
    ∃ a b, w = a++b ∧ N.Grow r a (z.shorten y u t eq) ∧
      N.Grow (z.shorten y u t eq) b z ∧ b.map Prod.fst = y::t ∧ a.length = u.length := by
  have data := g.data.2.2
  rw [empty,List.nil_append] at data
  have path : w.map Prod.fst ++ [z.tip] = u ++ y::(t++[z.tip]) := by
    rw [← data,eq];simp
  obtain ⟨a,b,k,e,ga,hk,hx⟩ := g.at_prefix path
  rw [empty,List.nil_append] at hk
  have he : k = z.shorten y u t eq :=
    Live.ext (ga.data.1.trans g.data.1.symm) (ga.data.2.1.trans g.data.2.1.symm) hk hx
  subst k
  rw [e] at g
  have gb := ga.remove g
  refine ⟨a,b,e,ga,gb,?_,?_⟩
  · exact List.append_cancel_left (gb.data.2.2.symm.trans eq)
  · have len := congrArg List.length ga.data.2.2
    simpa [empty,Live.shorten] using len.symm

theorem Build.erase {j : V × Option E}
    (cut : p++[x] = u++y::t) (simple : (p++[x]).Nodup)
    (free : ∀ v ∈ p++[x], ¬D v) (len : a.length = u.length)
    (piece : HasPiece L y t (b++[j]))
    (h : N.Build L D (s::ss) u (some y) (a++w)) :
    N.Build L D (s::ss) p (some x) ((a++b)++j::w) := by
  obtain ⟨c,loop,supp,word⟩ := piece
  obtain ⟨saved,l,plan,g⟩ := h
  refine ⟨saved,c::l,plan,fun F f rank edge ord fit => ?_⟩
  have k := g F f rank edge ord fit
  have result := Blocks.erase (p:=p) (d:=[x]) (tip:=some x) ⟨by simp,by simp⟩
    simple cut loop supp free k
  change A.Blocks F (L.spelling f) D (s::ss) (c::l) p (some x)
    (insertCycle u.length (L.cycle c y t) (a++w)) at result
  simpa [insertCycle,← len,word] using result

theorem chain_one (h : N.Chain y w x) (eq : w.map Prod.fst = [y]) :
    ∃ j, w = [(y,some j)] ∧ N.other y j = some x := by
  cases h with
  | nil => simp at eq
  | @cons _ _ _ j b edge tail =>
    have : b = [] := by simpa using eq
    subst b
    cases tail
    exact ⟨j,rfl,edge⟩

end
end Forest.Network
