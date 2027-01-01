import Shortest

/-! A complete plan determines its parent assignment. The roots already
inserted by a plan precede every not-yet-scanned start. -/
namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E : Type} {N : Network V E} {ss : List V} {s y : V}
    {w : Tape V E} {rank : V → Nat} {D : V → Prop} {a : V → Option E}

/-- Record the outgoing edge (if any) at each site of a word. -/
def lookup (w : Tape V E) (x : V) :=
  if has : ∃ e, (x,e) ∈ w then has.choose else none

theorem lookup_fits (h : (w.map Prod.fst).Nodup) : Fits (lookup w) w := by
  rintro ⟨v,j⟩ m
  have has : ∃ e, (v,e) ∈ w := ⟨j,m⟩
  change lookup w v = j
  rw [lookup,dite_eq_left has]
  exact (Prod.mk.inj (List.inj_on_of_nodup_map h has.choose_spec m rfl)).2

theorem lookup_mem {x : V} {e : E} (h : lookup w x = some e) : (x,some e) ∈ w := by
  unfold lookup at h
  split at h
  · rename_i has
    rw [← h]
    exact has.choose_spec
  · contradiction

theorem lookup_absent {x : V} (h : x ∉ w.map Prod.fst) : lookup w x = none := by
  apply dite_eq_right
  rintro ⟨e,m⟩
  exact h (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem Chain.labelled (p : N.Chain s w y) :
    ∀ v j, (v,j) ∈ w → ∃ e t, j = some e ∧ N.other v e = some t := by
  induction p with
  | nil => simp
  | @cons s x y e w edge _ ih =>
    intro v j h
    rcases List.mem_cons.mp h with eq|m
    · cases eq; exact ⟨e,x,rfl,edge⟩
    · exact ih _ _ m

theorem Chain.first (p : N.Chain s w y) (ne : w ≠ []) : s ∈ w.map Prod.fst := by
  cases p with
  | nil => contradiction
  | cons => simp

theorem Plan.sites (h : N.Plan D ss w) :
    (w.map Prod.fst).Nodup ∧ (∀ v ∈ w.map Prod.fst, ¬ D v) := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih
  | @stop D s ss w live _ ih =>
    refine ⟨List.nodup_cons.mpr ⟨fun m => ih.2 s m (.inr rfl),ih.1⟩,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with e|m
    · change v = s at e; rwa [e]
    · exact fun d => ih.2 v m (.inl d)
  | @attach D s y ss w u _ _ nd free _ _ ih =>
    rw [List.map_append]
    refine ⟨List.nodup_append.mpr ⟨nd,ih.1,?_⟩,?_⟩
    · intro v hv z hz e
      exact ih.2 z hz (.inr (e ▸ hv))
    · intro v hv
      rcases List.mem_append.mp hv with m|m
      · exact free v m
      · exact fun d => ih.2 v m (.inl d)

theorem Plan.legal (h : N.Plan D ss w) : N.Legal (lookup w) := by
  suffices ∀ v e, (v,some e) ∈ w → ∃ t, N.other v e = some t from
    fun v e m => this v e (lookup_mem m)
  induction h with
  | done => simp
  | skip _ _ ih => exact ih
  | stop _ _ ih =>
    intro v e m
    exact ih v e (by simpa using m)
  | attach path _ _ _ _ _ ih =>
    intro v e m
    rcases List.mem_append.mp m with a|b
    · obtain ⟨j,t,eq,edge⟩ := path.labelled _ _ a
      cases eq; exact ⟨t,edge⟩
    · exact ih _ _ b

def Earlier (N : Network V E) (rank : V → Nat) (a : V → Option E) (D : V → Prop)
    (ss : List V) := ∀ v, D v → ∃ r, Visits (N.follow a) v r ∧ a r = none ∧
      rank r ≤ rank v ∧ ∀ z ∈ ss, rank r ≤ rank z

theorem Earlier.drop (h : N.Earlier rank a D (s::ss)) : N.Earlier rank a D ss := by
  intro v hv
  obtain ⟨r,p,f,le,prior⟩ := h v hv
  exact ⟨r,p,f,le,fun z hz => prior z (List.mem_cons_of_mem _ hz)⟩

theorem Plan.ordered (h : N.Plan D ss w) (fit : Fits a w)
    (inc : ss.Pairwise (fun i j => rank i < rank j))
    (cover : ∀ v, ¬D v → v ∈ ss) (early : N.Earlier rank a D ss) :
    ∀ x, ∃ r, Visits (N.follow a) x r ∧ a r = none ∧ rank r ≤ rank x := by
  induction h with
  | @done D =>
    intro v
    have d : D v := by by_contra hv; simpa using cover v hv
    obtain ⟨r,p,f,le,_⟩ := early v d
    exact ⟨r,p,f,le⟩
  | @skip D s ss w old _ ih =>
    apply ih fit (List.pairwise_cons.mp inc).2 _ early.drop
    intro v hv
    rcases List.mem_cons.mp (cover v hv) with e|m
    · exact (hv (e.symm ▸ old)).elim
    · exact m
  | @stop D s ss w _ _ ih =>
    apply ih (fun v hv => fit _ (List.mem_cons_of_mem _ hv)) (List.pairwise_cons.mp inc).2
    · intro v hv
      rcases List.mem_cons.mp (cover v (fun d => hv (.inl d))) with e|m
      · exact (hv (.inr e)).elim
      · exact m
    · intro v hv
      rcases hv with d|e
      · exact early.drop v d
      · subst v
        exact ⟨s,.self ..,fit (s,none) (by simp),Nat.le_refl _,
          fun z hz => Nat.le_of_lt ((List.pairwise_cons.mp inc).1 z hz)⟩
  | @attach D s y ss w u walk ne _ free old _ ih =>
    apply ih fit.right (List.pairwise_cons.mp inc).2
    · intro v hv
      rcases List.mem_cons.mp (cover v (fun d => hv (.inl d))) with e|m
      · exact (hv (.inr (e.symm ▸ walk.first ne))).elim
      · exact m
    · intro v hv
      rcases hv with d|m
      · exact early.drop v d
      obtain ⟨r,p,f,_,prior⟩ := early y old
      exact ⟨r,((Legal.move walk fit.left).to_end m).then_visit p,f,
        prior v (cover v (free v m)),fun z hz => prior z (List.mem_cons_of_mem _ hz)⟩

theorem all_forests [Fintype V] [Fintype E] (U : N.Undirected) (inj : Function.Injective rank)
    (all : ∀ v, v ∈ ss) (inc : ss.Pairwise (fun i j => rank i < rank j))
    (prior : ∀ x, D x → ∀ v, rank x ≤ rank v) :
    N.AllForests D ss (U.orient inj) := by
  intro w plan
  have fit := lookup_fits plan.sites.1
  have rooted : N.Rooted rank (lookup w) := by
    refine ⟨plan.legal,plan.ordered fit inc (fun v _ => all v) ?_⟩
    intro x hx
    exact ⟨x,.self ..,lookup_absent (fun m => plan.sites.2 x m hx),
      Nat.le_refl _,fun v _ => prior x hx v⟩
  let b : N.Unrooted := ⟨labels (lookup w),rooted.acyclic U⟩
  have eq := (U.rooted inj b).unique rooted U inj (U.recover inj b)
  exact ⟨b,by rwa [eq]⟩

end
end Forest.Network
