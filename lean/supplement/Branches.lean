import Endpoints

/-! Forgetting an orientation. The descendants of any nonroot vertex are
closed across every selected edge except its own parent edge. -/
namespace Forest.Network
noncomputable section
open Classical
open scoped ENNReal
open Pieces Pieces.Turns
variable {V E : Type} {N : Network V E} {a b : V → Option E}
  {rank : V → Nat} {s : Finset E} {x y z : V} {e : E}

def labels [Fintype E] (a : V → Option E) : Finset E :=
  Finset.univ.filter (fun j => ∃ v, a v = some j)

@[simp] theorem label_mem [Fintype E] : e ∈ labels a ↔ ∃ v, a v = some e := by
  simp [labels]

theorem visited_link (h : N.Legal a) (sub : ∀ v j, a v = some j → j ∈ s)
    (path : Visits (N.follow a) x y) : N.Linked s x y := by
  apply path.closed (T:=N.Linked s x) (.refl ..)
  intro v hv
  by_cases fixed : N.follow a v = v
  · rwa [fixed]
  obtain ⟨j,hj,step⟩ := h.go fixed
  exact hv.trans (.edge (sub v j hj) step)

theorem cut_step (U : N.Undirected) (h : N.Legal a)
    (use : ∃ t, a t = some e) (edge : N.other y e = some z)
    (safe : y = x → a x ≠ some e) (path : Visits (N.follow a) y x) :
    Visits (N.follow a) z x := by
  obtain ⟨t,ht⟩ := use
  rcases U.unique _ _ _ edge _ _ (h.edge ht) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨n,k⟩ := path
    cases n with
    | zero =>
      have eq : y = x := k
      exact (safe eq (eq ▸ ht)).elim
    | succ n => exact ⟨n,by rwa [← Function.iterate_succ_apply]⟩
  · exact (Visits.self _ _).step.then_visit path

namespace Rooted
variable (h : N.Rooted rank a)
include h

theorem no_return (lab : a x = some e) : ¬ Visits (N.follow a) (N.follow a x) x := by
  intro path
  have ne : N.follow a x ≠ x := fun fixed => by
    have := (h.legal.stop x).mp fixed
    simp [lab] at this
  have small := h.descends x ne
  exact (lt_irrefl (h.height x)) (path.closed (T:=fun y => h.height y < h.height x)
    small (by
      intro v hv
      by_cases halt : N.follow a v = v
      · rwa [halt]
      · exact lt_trans (h.descends v halt) hv))

theorem once (U : N.Undirected) (hx : a x = some e) (hy : a y = some e) : x = y := by
  rcases U.unique _ _ _ (h.legal.edge hx) _ _ (h.legal.edge hy) with ⟨d,_⟩|⟨d,f⟩
  · exact d
  · apply (h.no_return hx).elim
    rw [f]
    exact ⟨1,by simpa using d.symm⟩

theorem acyclic [Fintype E] (U : N.Undirected) : N.Acyclic (labels a) := by
  intro j hj v w edge path
  obtain ⟨t,ht⟩ := label_mem.mp hj
  have alt : N.Linked ((labels a).erase j) t (N.follow a t) := by
    rcases U.unique _ _ _ (h.legal.edge ht) _ _ edge with ⟨u,b⟩|⟨u,b⟩
    · rwa [b,u]
    · rw [b,u]; exact path.symm U
  apply h.no_return ht
  apply alt.closed (T:=fun y => Visits (N.follow a) y t) (.self ..)
  intro y z k hk arrow step
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
  exact cut_step U h.legal (label_mem.mp mem) arrow
    (fun _ eq => ne (Option.some.inj (eq.symm.trans ht))) step

def rootOf (x : V) := (h.root x).choose

theorem to_root (x : V) : Visits (N.follow a) x (h.rootOf x) :=
  (h.root x).choose_spec.1

theorem root_fixed (x : V) : N.follow a (h.rootOf x) = h.rootOf x :=
  (h.legal.stop _).mpr (h.root x).choose_spec.2.1

theorem root_of_reached (p : Visits (N.follow a) x y) (fixed : N.follow a y = y) :
    y = h.rootOf x := by
  rcases p.comparable (h.to_root x) with k|k
  · exact (k.closed (T:=fun u => u = y) rfl (by intro u hu; rwa [hu])).symm
  · exact k.closed (T:=fun u => u = h.rootOf x) rfl
      (by intro u hu; rw [hu,h.root_fixed])

theorem root_next (x : V) : h.rootOf (N.follow a x) = h.rootOf x :=
  h.root_of_reached ((Visits.self _ x).step.then_visit (h.to_root _)) (h.root_fixed _)

theorem root_linked [Fintype E] (U : N.Undirected)
    (path : N.Linked (labels a) x y) : h.rootOf x = h.rootOf y := by
  apply path.closed (T:=fun v => h.rootOf x = h.rootOf v) rfl
  intro u v j hj edge old
  obtain ⟨t,ht⟩ := label_mem.mp hj
  apply old.trans
  rcases U.unique _ _ _ edge _ _ (h.legal.edge ht) with ⟨d,f⟩|⟨d,f⟩
  · rw [d,f,h.root_next]
  · rw [d,f,h.root_next]

theorem min_root [Fintype E] (U : N.Undirected)
    (path : N.Linked (labels a) x y) : rank (h.rootOf x) ≤ rank y := by
  rw [h.root_linked U path]
  exact (h.root y).choose_spec.2.2

theorem reaches_root [Fintype E] (x : V) : N.Linked (labels a) x (h.rootOf x) :=
  visited_link h.legal (fun v _ hv => label_mem.mpr ⟨v,hv⟩) (h.to_root x)

theorem same_root [Fintype E] (g : N.Rooted rank b)
    (U : N.Undirected) (inj : Function.Injective rank)
    (eq : labels a = labels b) (x : V) : h.rootOf x = g.rootOf x := by
  apply inj
  apply Nat.le_antisymm
  · exact h.min_root U (by rw [eq]; exact g.reaches_root _)
  · exact g.min_root U (by rw [← eq]; exact h.reaches_root _)

theorem unique [Fintype E] (g : N.Rooted rank b)
    (U : N.Undirected) (inj : Function.Injective rank) (eq : labels a = labels b) :
    a = b := by
  funext x
  by_contra clash
  have reach : Visits (N.follow a) (g.rootOf x) x := by
    apply (g.to_root x).closed (T:=fun y => Visits (N.follow a) y x) (.self ..)
    intro y hy
    by_cases fixed : N.follow b y = y
    · rwa [fixed]
    obtain ⟨j,hj,step⟩ := g.legal.go fixed
    have use : ∃ v, a v = some j := by rw [← label_mem,eq,label_mem]; exact ⟨y,hj⟩
    exact cut_step U h.legal use step (fun ey hv => clash (hv.trans (ey ▸ hj).symm)) hy
  rw [← h.same_root g U inj eq] at reach
  have ex : x = h.rootOf x := reach.closed (T:=fun z => z = h.rootOf x) rfl
    (by intro u hu; rw [hu,h.root_fixed])
  apply clash
  calc
    a x = none := (h.legal.stop x).mp (by rw [ex,h.root_fixed])
    _ = b x := ((g.legal.stop x).mp (by rw [ex,h.same_root g U inj eq,g.root_fixed])).symm

theorem weight [Fintype V] [Fintype E] (U : N.Undirected) (w : E → ℝ≥0∞) :
    Letters.treeWeight a w = ∏ j ∈ labels a, w j := by
  let active := Finset.univ.filter (fun x => a x ≠ none)
  have pick (x : V) (m : x ∈ active) : ∃ j, a x = some j := by
    cases e : a x with
    | none => exact ((Finset.mem_filter.mp m).2 e).elim
    | some j => exact ⟨j,rfl⟩
  have obj : Letters.treeWeight a w = ∏ x ∈ active, (a x).elim 1 w := by
    unfold active Letters.treeWeight
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro v _
    cases a v <;> simp
  rw [obj]
  apply Finset.prod_bij (fun x m => (pick x m).choose)
  · intro x m; exact label_mem.mpr ⟨x,(pick x m).choose_spec⟩
  · intro x mx y my e
    exact h.once U (pick x mx).choose_spec ((pick y my).choose_spec.trans (congrArg some e.symm))
  · intro j hj
    obtain ⟨v,hv⟩ := label_mem.mp hj
    have m : v ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hv]⟩
    exact ⟨v,m,Option.some.inj ((pick v m).choose_spec.symm.trans hv)⟩
  · intro x m; exact congrArg (fun z : Option E => z.elim 1 w) (pick x m).choose_spec

end Rooted
end
end Forest.Network
