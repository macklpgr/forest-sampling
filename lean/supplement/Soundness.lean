import SaveSound
import Bridge

namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E B C : Type} [Fintype E] {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {F : ForestMap V} {par : V → Option E}
    {D : V → Prop} {ss p : List V} {tip : Option V} {l : List C}
    {w : Tape V E} {rank : V → Nat}

/-- Every local certificate can be read by the individual-instruction
machine. No assumption on which certificates exhaust the alphabet. -/
theorem valid_blocks (edges : N.ParentEdges F par) (cycles : N.CycleEdges L)
    (h : A.Blocks F (L.spelling par) D ss l p tip w)
    (ok : Ordered F rank D ss) (nd : ss.Nodup) : N.Valid D ss p tip w nd := by
  induction h with
  | done =>
    refine ⟨?_,by simp⟩
    exact (N.terminal []).mpr rfl
  | @save D s ss l p d tip x rest st path simple rep free _ ih =>
    have tail := ih ok.next_start (List.nodup_cons.mp nd).2
    exact save_sound edges ok nd st path simple rep free tail.1
  | @erase D s ss c l p d u tip y t rest st simple e loop supp free child ih =>
    have a := child.lift.1 s ss y rfl rfl
    have step := (lift_erase a simple e loop supp).1
    have m : s ∈ p++d := (step.full (by rw [e];simp) s).mpr (.self ..)
    have live := free s m
    have hy := free y (by rw [e];simp)
    have tail := ih ok nd
    let b := initial s ss D (List.nodup_cons.mp nd).2 live
    have start : N.machine.Accept (some b) rest := by
      have g := tail.1
      rw [Live.boot,dite_eq_right live] at g
      exact g
    have lead : N.Lead b u y rest := tail.2 s ss _ live rfl y rfl hy
    have result := insert_sound cycles (s:=b) rfl st simple e loop supp free start lead
    apply valid_at live
    exact ⟨result.1,fun v ev _ => result.2 v ev⟩

variable {G : B → ForestMap V} {assign : B → V → Option E}

theorem sound (edges : ∀ b, N.ParentEdges (G b) (assign b)) (cycles : N.CycleEdges L)
    (ok : ∀ b, Ordered (G b) rank D ss) (nd : ss.Nodup)
    (r : A.StackRun G (L.spells assign) ss D) :
    N.machine.Accept (Live.boot D ss nd) r.raw :=
  (valid_blocks (edges _) cycles r.history (ok _) nd).1

theorem build_code (edges : ∀ b, N.ParentEdges (G b) (assign b)) (cycles : N.CycleEdges L)
    (ok : ∀ b, Ordered (G b) rank D ss) (nd : ss.Nodup)
    (uniq : Function.Injective (fun a : A.StackRun G (L.spells assign) ss D => a.raw))
    (cover : ∀ word, N.machine.Accept (Live.boot D ss nd) word →
      ∃ r : A.StackRun G (L.spells assign) ss D, r.raw = word) :
    N.Code L G assign ss D := by
  refine ⟨nd,uniq,fun w => ⟨cover w,?_⟩⟩
  rintro ⟨r,rfl⟩
  exact sound edges cycles ok nd r

end
end Forest.Network
