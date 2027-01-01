import Decode
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} [Fintype E] {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {F : ForestMap V} {par : V → Option E}
    {D : V → Prop} {s x : V} {ss p d : List V} {tip : Option V}
    {w : Tape V E} {rank : V → Nat}

variable {l : List C}

theorem decode_save (edges : N.ParentEdges F par) (ok : Ordered F rank D (s::ss))
    (nd : (s::ss).Nodup) (new : d ≠ []) (path : Steps F.next s (p++d) x)
    (simple : (p++d).Nodup) (rep : x ∈ p++d)
    (tail : N.Decoded L par (fun v => D v ∨ Visits F.next s v) ss w l) :
    N.Decoded L par D (s::ss) (newFinal (L.spelling par) D (p++d) ++ w) l := by
  rw [update path rep] at tail
  by_cases old : D s
  · have empty : active D (p++d) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have a := List.mem_filter.mp hv
      exact (of_decide_eq_true a.2) ((path.seen a.1).closed old ok.closed)
    simp only [empty,List.not_mem_nil,or_false] at tail
    simpa [newFinal,empty] using Decoded.skip old tail
  let a := initial s ss D (List.nodup_cons.mp nd).2 old
  refine Decoded.save (List.nodup_cons.mp nd).2 old ?_ ?_ ?_ tail
  · rcases ok.save_cases path simple rep new with
      ⟨_,_,rfl,rfl,fixed⟩|⟨b,z,_,_,walk,done⟩
    · have eq : active D ([]++[s]) = [s] := by simp [active,old]
      rw [newFinal,eq]
      change N.Cut a [(s,par s)] _
      rw [(edges s).1 fixed]
      apply save_cut (Grow.nil a)
      change a.pop = _
      simp [Live.pop,a,initial]
    · let path' := active D (p++d)
      change Steps F.next s path' z at walk
      have first : path' ≠ [] := by
        intro h
        rw [h] at walk
        cases walk
        exact old done
      have fresh (v : V) (m : v ∈ path') : ¬D v :=
        of_decide_eq_true (List.mem_filter.mp m).2
      have action (v : V) (m : v ∈ path') :
          ∃ e, par v = some e ∧ N.other v e = some (F.next v) := by
        apply (edges v).2
        intro fixed
        have zv : z = v := (walk.to_end m).closed (T:=fun t => t = v) rfl
          (by intro t h; rwa [h])
        exact fresh v m (zv ▸ done)
      have asimple : (a.wait++path').Nodup := simple.filter _
      obtain ⟨t,u,e,g,full,word,last⟩ :=
        along (s:=a) (a:=par) (N:=N) walk first asimple fresh action
      have full' : t.wait++[t.tip] = path' := full
      have endpoint : t.D z := by rw [g.data.1]; exact done
      have save : t.move z = Live.boot (fun v => D v ∨ v ∈ path') ss
          (List.nodup_cons.mp nd).2 := by
        rw [Live.move,dite_eq_left endpoint,Live.save]
        have dl : t.later = ss := g.data.2.1
        have q : t.D = D := g.data.1
        have he : (fun v => t.D v ∨ v ∈ t.wait ∨ v = t.tip) =
            (fun v => D v ∨ v ∈ path') := by
          funext v; simp [q,← full']
        rw [he]
        congr 1
      change N.Cut a (spelled par path') _
      rw [word]
      apply save_cut g
      simpa [machine,last] using save
  · simp [newFinal,Function.comp_def]
  · simp [newFinal,spelled,Letters.spelling,Function.comp_def]

theorem decode_blocks (edges : N.ParentEdges F par) (cycles : N.CycleEdges L)
    (h : A.Blocks F (L.spelling par) D ss l p tip w)
    (ok : Ordered F rank D ss) (nd : ss.Nodup) : N.Decoded L par D ss w l := by
  induction h with
  | done all => exact .done all
  | save st path simple rep _ _ ih =>
    exact decode_save edges ok nd st.1 path simple rep (ih ok.next_start (List.nodup_cons.mp nd).2)
  | @erase D s ss c l p d u tip y t rest _ simple e loop supp free child ih =>
    have arrived := child.lift.1 s ss y rfl rfl
    have step := (lift_erase arrived simple e loop supp).1
    have m : s ∈ p++d := (step.full (by rw [e];simp) s).mpr (.self ..)
    have live := free s m
    have hy := free y (by rw [e];simp)
    have tail := valid_blocks edges cycles child ok nd
    let s0 := initial s ss D (List.nodup_cons.mp nd).2 live
    have lead : N.Lead s0 u y rest := tail.2 s ss _ live rfl y rfl hy
    obtain ⟨a,b,r,rfl,g,rfl,rfl⟩ := lead
    have n : (r.wait ++ r.tip::t).Nodup := e ▸ simple
    have clear (z : V) (hz : z ∈ r.tip::t) : ¬r.D z := by
      rw [g.data.1]
      exact free z (by rw [e]; exact List.mem_append_right _ hz)
    obtain ⟨endPos,extWord,j,k,_,spelling,back,_⟩ := cycle_return cycles loop supp n clear
    have len : r.wait.length = a.length := by simp [g.data.2.2,s0,initial]
    rw [insertCycle,len,List.take_left,List.drop_left]
    have cut : N.Cut s0 (a ++ L.cycle c r.tip t) (some r) := by
      refine ⟨a++extWord,endPos,j,by simp [spelling],g.append k,?_,back⟩
      intro z hz
      have ez := Option.some.inj (back.symm.trans hz)
      subst z
      simp [k.data.2.2]
    exact .erase (List.nodup_cons.mp nd).2 live cut g.data.2.1 len
      ⟨r.tip,t,(List.nodup_append.mp n).2.1,loop,supp,rfl⟩ g (ih ok nd)

variable {B : Type} {G : B → ForestMap V} {assign : B → V → Option E}

def Distinct (D : V → Prop) (assign : B → V → Option E) :=
  ∀ b b', (∀ v, ¬D v → assign b v = assign b' v) → b = b'

theorem raw_injective (edges : ∀ b, N.ParentEdges (G b) (assign b)) (cycles : N.CycleEdges L)
    (ok : ∀ b, Ordered (G b) rank D ss) (nd : ss.Nodup)
    (names : Named L) (distinct : Distinct D assign) :
    Function.Injective (fun a : A.StackRun G (L.spells assign) ss D => a.raw) := by
  rintro ⟨b,l,w,h⟩ ⟨b',l',w',k⟩ eq
  change w = w' at eq
  have a := decode_blocks (edges b) cycles h (ok b) nd
  have a' := decode_blocks (edges b') cycles k (ok b') nd
  obtain ⟨el,ep⟩ := a.unique names a' eq
  have := distinct b b' ep
  subst b'; subst l'; subst w'
  rfl

theorem code_of_cover (edges : ∀ b, N.ParentEdges (G b) (assign b)) (cycles : N.CycleEdges L)
    (ok : ∀ b, Ordered (G b) rank D ss) (nd : ss.Nodup)
    (names : Named L) (distinct : Distinct D assign)
    (cover : ∀ word, N.machine.Accept (Live.boot D ss nd) word →
      ∃ r : A.StackRun G (L.spells assign) ss D, r.raw = word) :
    N.Code L G assign ss D :=
  build_code edges cycles ok nd (raw_injective edges cycles ok nd names distinct) cover

end
end Forest.Network
