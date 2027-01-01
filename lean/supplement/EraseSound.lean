import Advance

namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} [Fintype E] {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {c : C} {x y : V}
    {s r : Live V} {p q t u d : List V} {w : Tape V E}

def CycleEdges (N : Network V E) (L : A.Letters E) :=
  ∀ c v, P.hits c v →
    N.other v ((L.flagged c).getD (L.arrow c v)) = some (A.next c v)

theorem cycle_return (edges : N.CycleEdges L)
    (loop : Steps (A.next c) r.tip (r.tip::t) r.tip)
    (supp : ∀ z, z ∈ r.tip::t ↔ P.hits c z)
    (nd : (r.wait ++ r.tip::t).Nodup)
    (free : ∀ z ∈ r.tip::t, ¬ r.D z) :
    ∃ a b j, N.Grow r b a ∧ a.wait ++ [a.tip] = r.wait ++ r.tip::t ∧
      L.cycle c r.tip t = b++[j] ∧
      N.machine.step (some a) j = some r ∧
      ∀ w, N.machine.Accept (some a) (j::w) ↔ N.machine.Accept (some r) w := by
  cases flag : L.flagged c with
  | some e =>
    have hr := (supp r.tip).mp (by simp)
    obtain ⟨et,word⟩ := L.dimer flag hr (List.nodup_append.mp nd).2.1 loop
    have edge : N.other r.tip e = some (A.next c r.tip) := by
      simpa [flag] using edges c r.tip hr
    have active := free (A.next c r.tip) (by simp [et])
    have fresh : A.next c r.tip ∉ r.wait := fun h =>
      (List.nodup_append.mp nd).2.2 _ h _ (by simp [et]) rfl
    have ne := (L.flip c e flag r.tip hr).1
    let a := r.push _ active fresh ne
    refine ⟨a,[(r.tip,some e)],(a.tip,none),.cons edge active fresh ne (.nil _),
      by simp [a,Live.push,et],word,?_⟩
    constructor
    · exact a.pop_last r.wait r.tip rfl
    intro w
    rw [N.accept_pop,a.pop_last r.wait r.tip rfl]
    rfl
  | none =>
    have ok (v : V) (hv : v ∈ r.tip::t) : N.other v (L.arrow c v) = some (A.next c v) := by
      simpa [flag] using edges c v ((supp v).mp hv)
    obtain ⟨a,b,e,g,path,word,last⟩ := along (a:=fun v => some (L.arrow c v))
      (N:=N) loop (by simp) nd free (fun v hv => ⟨_,rfl,ok v hv⟩)
    refine ⟨a,b,(a.tip,some e),g,path,by simpa [Letters.cycle,flag,spelled] using word,?_⟩
    have nt : t ≠ [] := by
      intro h
      subst t
      have se : a.tip = r.tip := by
        simpa using congrArg List.head? (congrArg List.reverse path)
      exact N.loopless a.tip e (last.trans (congrArg some se.symm))
    obtain ⟨k,z,h⟩ := Live.last_split nt
    have eq : a.wait++[a.tip] = (r.wait++r.tip::k)++[z] := by
      simpa [h] using path
    have ez : a.tip = z := by simpa using congrArg List.head? (congrArg List.reverse eq)
    subst z
    have ea := List.append_cancel_right eq
    have pos : a.shorten r.tip r.wait k ea = r :=
      Live.ext g.data.1 g.data.2.1 rfl rfl
    constructor
    · simp [machine,last,a.move_back _ _ _ ea,pos]
    intro w
    rw [N.accept_edge _ _ last,a.move_back _ _ _ ea,pos]

def Prior (N : Network V E) (s : Live V) (p : List V) (tip : Option V) (w : Tape V E) :=
  ∀ x, tip = some x → N.Lead s p x w

theorem insert_sound {tip : Option V} (edges : N.CycleEdges L)
    (empty : s.wait = []) (st : Starts tip d)
    (nd : (p++d).Nodup) (eq : p++d = u++y::t)
    (loop : Steps (A.next c) y (y::t) y) (supp : ∀ z, z ∈ y::t ↔ P.hits c z)
    (free : ∀ v ∈ p++d, ¬ s.D v)
    (old : N.machine.Accept (some s) w) (lead : N.Lead s u y w) :
    let word := insertCycle u.length (L.cycle c y t) w
    N.machine.Accept (some s) word ∧ N.Prior s p tip word := by
  obtain ⟨a,b,r,rfl,g,rfl,rfl⟩ := lead
  have n : (r.wait ++ r.tip::t).Nodup := eq ▸ nd
  have clear (z : V) (hz : z ∈ r.tip::t) : ¬r.D z := by
    rw [g.data.1]
    exact free z (by rw [eq]; exact List.mem_append_right _ hz)
  obtain ⟨endPos,extWord,j,k,path,spelling,_,resume⟩ := cycle_return edges loop supp n clear
  have len : r.wait.length = a.length := by simp [g.data.2.2,empty]
  have e : insertCycle r.wait.length (L.cycle c r.tip t) (a++b) =
      (a++extWord) ++ j::b := by simp [insertCycle,len,spelling]
  change N.machine.Accept _ _ ∧ _
  rw [e]
  have both := g.append k
  refine ⟨?_,fun _ h => both.lead empty st (path.trans eq.symm) _ h⟩
  rw [both.accept,resume]
  exact (g.accept b).mp old

end
end Forest.Network
