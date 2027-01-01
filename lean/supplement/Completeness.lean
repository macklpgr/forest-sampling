import BuildErase
import BuildSave

/-! Reconstruction in the opposite direction. An accepted word shortens
by one instruction at a time. On a loop or dimer we return to the child
position with its original waiting arrows, then reinsert the deleted
segment. Only the non-erased paths enter the forest catalogue. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} [Fintype V] [Fintype E] {N : Network V E}
    {P : Pieces V C} {A : P.Turns} {L : A.Letters E}
    {D : V → Prop} {s : V} {ss : List V} {w a : Tape V E} {t : Live V}

omit [Fintype V] [Fintype E] in
theorem live_simple (t : Live V) : (t.wait++[t.tip]).Nodup := by
  refine List.nodup_append.mpr ⟨t.nd,by simp,?_⟩
  intro v hv u hu e
  exact t.fresh ((e.trans (List.mem_singleton.mp hu)) ▸ hv)

omit [Fintype V] [Fintype E] in
theorem live_free (t : Live V) (eq : t.D = D) (v : V) (m : v ∈ t.wait++[t.tip]) : ¬ D v := by
  rw [← eq]
  rcases List.mem_append.mp m with h|h
  · exact t.free _ h
  · rw [List.mem_singleton.mp h]; exact t.active

theorem build_round (catalogue : N.AllPieces L) (nd : ss.Nodup) (live : ¬D s)
    (next : ∀ (U : V → Prop) (w : Tape V E),
      N.machine.Accept (Live.boot U ss nd) w → N.Build L U ss [] none w)
    (g : N.Grow (initial s ss D nd live) a t)
    (run : N.machine.Accept (some t) w) :
    N.Build L D (s::ss) t.wait (some t.tip) (a++w) := by
  induction w generalizing a t with
  | nil => simp [Machine.Accept,machine] at run
  | cons j w ih =>
    have data : t.D = D := g.data.1
    have later : t.later = ss := g.data.2.1
    have sites : t.wait = a.map Prod.fst := g.data.2.2
    have allowed := (show N.machine.legal (some t) j by
      rw [Machine.Accept] at run; exact run.2.1)
    obtain ⟨v,j⟩ := j
    have vertex : v = t.tip := allowed.1
    subst v
    cases j with
    | none =>
      rw [N.accept_pop] at run
      by_cases empty : t.wait = []
      · have ae : a = [] := by simpa using sites.symm.trans empty
        subst a
        cases g
        rw [Live.pop,dite_eq_left empty] at run
        exact Build.stop live (next _ _ run)
      obtain ⟨u,y,eq⟩ := Live.last_split empty
      rw [t.pop_last u y eq] at run
      obtain ⟨b,h,rfl,gb,gh,labels,len⟩ := g.chop rfl eq
      have hy : (t.shorten y u [] eq).tip = y := rfl
      obtain ⟨e,he,inc⟩ := chain_one gh.chain labels
      have piece : HasPiece L y [t.tip] (h++[(t.tip,none)]) := by
        rw [he]; exact catalogue.dimer _ _ _ inc
      have split : t.wait++[t.tip] = u++[y,t.tip] := by simp [eq]
      exact Build.erase split (live_simple t) (live_free t data) len piece (ih gb run)
    | some e =>
      obtain ⟨x,edge⟩ : ∃ x, N.other t.tip e = some x := by
        cases eq : N.other t.tip e with
        | none => exact (allowed.2 e rfl eq).elim
        | some x => exact ⟨x,rfl⟩
      rw [N.accept_edge _ _ edge] at run
      by_cases hit : t.D x
      · rw [Live.move,dite_eq_left hit,Live.save] at run
        have endEq : Live.boot (fun v => t.D v ∨ v ∈ t.wait ∨ v = t.tip) t.later t.order =
            Live.boot (fun v => D v ∨ v ∈ t.wait ∨ v = t.tip) ss nd := by
          rw [data];congr 1
        rw [endEq] at run
        have saved := next _ _ run
        have path : N.Chain s (a++[(t.tip,some e)]) x :=
          g.chain.append (.cons edge (.nil _))
        have eq : (a++[(t.tip,some e)]).map Prod.fst = t.wait++[t.tip] := by simp [sites]
        have done : D x := data ▸ hit
        simpa using Build.attach path eq (live_simple t) (live_free t data) done saved
      by_cases cycle : x ∈ t.wait
      · obtain ⟨u,k,eq⟩ := List.append_of_mem cycle
        rw [t.move_back x u k eq] at run
        obtain ⟨b,h,rfl,gb,gh,labels,len⟩ := g.chop rfl eq
        have path : N.Chain x (h++[(t.tip,some e)]) x :=
          gh.chain.append (.cons edge (.nil _))
        have split : t.wait++[t.tip] = u++x::(k++[t.tip]) := by simp [eq]
        have simple := live_simple t
        have loop := (List.nodup_append.mp
          (split ▸ simple : (u++x::(k++[t.tip])).Nodup)).2.1
        have piece := catalogue.ordinary x (k++[t.tip]) _ path (by simp [labels]) loop
        exact Build.erase split simple (live_free t data) len piece (ih gb run)
      have ne : x ≠ t.tip := fun e' => N.loopless _ _ (by rwa [e'] at edge)
      rw [Live.move,dite_eq_right hit,dite_eq_right cycle,dite_eq_right ne] at run
      have ga := g.append (Grow.cons edge hit cycle ne (.nil _))
      have child := ih ga run
      have step : N.Build L D (s::ss) (t.wait++[t.tip]) (some x)
          ((a++[(t.tip,some e)])++w) := child
      simpa using step.unpush

theorem build_word (catalogue : N.AllPieces L) (nd : ss.Nodup)
    (run : N.machine.Accept (Live.boot D ss nd) w) :
    N.Build L D ss [] none w := by
  induction ss generalizing D w with
  | nil =>
    have eq := (N.terminal _).mp run
    subst w
    refine ⟨[],[],.done,fun F f rank edge ord fit => .done ?_⟩
    intro v
    by_contra hv
    simpa using ord.covers v hv
  | cons s ss ih =>
    rw [Live.boot] at run
    split at run
    · rename_i old
      exact Build.skip old (ih _ run)
    · rename_i live
      let g : N.Grow (initial s ss D (List.nodup_cons.mp nd).2 live) [] _ :=
        Grow.nil (initial s ss D (List.nodup_cons.mp nd).2 live)
      exact (build_round catalogue _ live (fun _ _ h => ih _ h) g run).start

variable {B : Type} {G : B → ForestMap V} {assign : B → V → Option E} {rank : V → Nat}

theorem catalogue_code (edges : ∀ b, N.ParentEdges (G b) (assign b)) (cycles : N.CycleEdges L)
    (ok : ∀ b, Ordered (G b) rank D ss) (nd : ss.Nodup)
    (names : Named L) (distinct : Distinct D assign)
    (pieces : N.AllPieces L) (forests : N.AllForests D ss assign) :
    N.Code L G assign ss D := by
  apply code_of_cover edges cycles ok nd names distinct
  intro word accept
  obtain ⟨saved,l,plan,h⟩ := build_word pieces nd accept
  obtain ⟨b,matchLabels⟩ := forests _ plan
  exact ⟨⟨b,l,word,h _ _ rank (edges b) (ok b) matchLabels⟩,rfl⟩

end
end Forest.Network
