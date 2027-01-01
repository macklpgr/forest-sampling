import Absorption
import Tape

/-! A position just before a draw. The waiting list is in forward order
and excludes the tip. The remaining starts exclude the current round.
None means that all starts have been scanned. -/
namespace Forest
noncomputable section
open Classical
variable {V E : Type}

structure Live (V : Type) where
  D : V → Prop
  later : List V
  wait : List V
  tip : V
  order : later.Nodup
  nd : wait.Nodup
  fresh : tip ∉ wait
  free : ∀ v ∈ wait, ¬ D v
  active : ¬ D tip

namespace Live

theorem ext {a b : Live V} (d : a.D = b.D) (l : a.later = b.later)
    (p : a.wait = b.wait) (x : a.tip = b.tip) : a = b := by
  cases a; cases b; simp_all

instance [Fintype V] : Finite (Live V) :=
  Finite.of_injective (fun s : Live V =>
    (s.D,(⟨s.later,s.order⟩ : {l : List V // l.Nodup}),
      (⟨s.wait,s.nd⟩ : {l : List V // l.Nodup}),s.tip)) (by
      intro a b e
      simp only [Prod.mk.injEq,Subtype.mk.injEq] at e
      exact ext e.1 e.2.1 e.2.2.1 e.2.2.2)

def boot (D : V → Prop) : (l : List V) → l.Nodup → Option (Live V)
  | [],_ => none
  | s::ss,h =>
    if done : D s then boot D ss (List.nodup_cons.mp h).2
    else some ⟨D,ss,[],s,(List.nodup_cons.mp h).2,by simp,by simp,by simp,done⟩

theorem boot_done (D : V → Prop) (l : List V) (nd : l.Nodup) :
    boot D l nd = none ↔ ∀ v ∈ l, D v := by
  induction l with
  | nil => simp [boot]
  | cons s ss ih =>
    by_cases h : D s <;> simp [boot,h,ih]

theorem last_split {p : List V} (h : p ≠ []) : ∃ u x, p = u ++ [x] := by
  cases e : p.reverse with
  | nil => exact (h (by simpa using congrArg List.reverse e)).elim
  | cons x l => exact ⟨l.reverse,x,by simpa using congrArg List.reverse e⟩

def shorten (s : Live V) (x : V) (u t : List V) (e : s.wait = u ++ x::t) : Live V where
  D := s.D
  later := s.later
  wait := u
  tip := x
  order := s.order
  nd := (List.nodup_append.mp (e ▸ s.nd : (u++x::t).Nodup)).1
  fresh := fun h => (List.nodup_append.mp
    (e ▸ s.nd : (u++x::t).Nodup)).2.2 _ h _ (by simp) rfl
  free := fun v h => s.free v (by rw [e];simp [h])
  active := s.free x (by rw [e];simp)

def pop (s : Live V) : Option (Live V) :=
  if empty : s.wait = [] then boot (fun v => s.D v ∨ v = s.tip) s.later s.order
  else
    let a := last_split empty
    some (s.shorten a.choose_spec.choose a.choose [] a.choose_spec.choose_spec)

def push (s : Live V) (x : V) (done : ¬ s.D x) (fresh : x ∉ s.wait) (ne : x ≠ s.tip) :
    Live V where
  D := s.D
  later := s.later
  wait := s.wait ++ [s.tip]
  tip := x
  order := s.order
  nd := by
    refine List.nodup_append.mpr ⟨s.nd,by simp,?_⟩
    intro v hv y hy eq
    have e := List.mem_singleton.mp hy
    exact s.fresh ((eq.trans e) ▸ hv)
  fresh := by simp [fresh,ne]
  free := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact s.free v h
    · rw [List.mem_singleton.mp h]; exact s.active
  active := done

def save (s : Live V) := boot
  (fun v => s.D v ∨ v ∈ s.wait ∨ v = s.tip) s.later s.order

def move (s : Live V) (x : V) : Option (Live V) :=
  if done : s.D x then s.save
  else if hit : x ∈ s.wait then
    let a := List.append_of_mem hit
    some (s.shorten x a.choose a.choose_spec.choose a.choose_spec.choose_spec)
  else if self : x = s.tip then some s
  else some (s.push x done hit self)

theorem move_back (s : Live V) (y : V) (u t : List V) (e : s.wait = u ++ y::t) :
    s.move y = some (s.shorten y u t e) := by
  have hy : y ∈ s.wait := by rw [e]; simp
  rw [move,dite_eq_right (s.free y hy),dite_eq_left hy]
  let a := List.append_of_mem hy
  have split := a.choose_spec.choose_spec
  let h := s.shorten y a.choose a.choose_spec.choose split
  have k : a.choose = u :=
    Pieces.Turns.before h.fresh (s.shorten y u t e).fresh (split.symm.trans e)
  exact congrArg some (ext rfl rfl k rfl)

theorem pop_last (s : Live V) (u : List V) (x : V) (e : s.wait = u ++ [x]) :
    s.pop = some (s.shorten x u [] e) := by
  have h : s.wait ≠ [] := by simp [e]
  rw [pop,dite_eq_right h]
  let a := last_split h
  have split := a.choose_spec.choose_spec.symm.trans e
  have eq : a.choose_spec.choose = x := by
    simpa using congrArg List.head? (congrArg List.reverse split)
  have k : a.choose = u := List.append_cancel_right (by rwa [eq] at split)
  exact congrArg some (ext rfl rfl k eq)

def rank : Option (Live V) → Nat
  | none => 0
  | some s => s.later.length + s.wait.length + 1

theorem boot_rank (D : V → Prop) (l : List V) (nd : l.Nodup) :
    rank (boot D l nd) ≤ l.length := by
  induction l with
  | nil => simp [boot,rank]
  | cons s ss ih =>
    rw [boot]
    split
    · exact Nat.le.step (ih _)
    · simp [rank]

theorem pop_rank (s : Live V) : rank s.pop < rank (some s) := by
  by_cases empty : s.wait = []
  · rw [pop,dite_eq_left empty]
    exact Nat.lt_succ_of_le (le_trans (boot_rank ..) (Nat.le_add_right ..))
  obtain ⟨u,x,h⟩ := last_split empty
  rw [s.pop_last u x h]
  change s.later.length + u.length + 1 < s.later.length + s.wait.length + 1
  rw [h,List.length_append]
  simp

end Live
end
end Forest
