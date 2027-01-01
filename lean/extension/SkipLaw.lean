import PinGraph

/-! The skipped sampler has the full count law conditioned on a single
draw at the first vertex, with that draw removed. No conditioning on an
event of zero probability is required. -/
namespace Forest.Network
noncomputable section
open Classical Pieces Pieces.Turns
open scoped ENNReal
variable {V E : Type} [Fintype V] [Fintype E] {N : Network V E}

/-- Actual accepted words when v is first and is already finished. -/
abbrev SkipWords (N : Network V E) (o : Order V) (v : V) :=
  N.Words (Live.boot (fun x => x = v) (o.first v).vertices (o.first v).once)

namespace Undirected
variable (U : N.Undirected) (o : Order V) (v : V)

def skipPairs : N.SkipWords o v ≃ N.Unrooted × N.pieces.Height v 0 :=
  (U.skipped o v).bijection.trans
    (Equiv.prodCongr (Equiv.refl _) (avoidEquiv N.pieces v))

theorem skip_tag (r : U.letters.Skip (U.roots (o.first v)) (U.parent (o.first v))
    (o.first v).vertices v) :
    (U.skipPairs o v ((U.skipped o v).code.equivalence r)).1 = r.output ∧
    (U.skipPairs o v ((U.skipped o v).code.equivalence r)).2.val = N.pieces.heap r.log := by
  let c := U.skipped o v
  let e := c.code.equivalence
  let b := stackEquiv N.turns (U.roots (o.first v)) (U.letters.spells (U.parent (o.first v)))
    (o.first v).vertices (fun x => x = v) c.all (fun b => (c.orientation b).closed)
  change (b (e.symm (e r))).1 = _ ∧ (b (e.symm (e r))).2.val = _
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

theorem skipped_data (r : N.SkipWords o v) :
    N.probability r.val = N.D v *
      ((∏ x, (N.D x)⁻¹) * (∏ e ∈ (U.skipPairs o v r).1.val, N.weight e) *
        mass (U.letters.q N.weight N.D) (U.skipPairs o v r).2.val) ∧
    ∀ x, number r.val x = ((U.skipPairs o v r).2.val.queue x).length +
      if x = v then 0 else 1 := by
  let c := U.skipped o v
  obtain ⟨a,rfl⟩ := c.code.equivalence.surjective r
  obtain ⟨left,right⟩ := U.skip_tag o v a
  rw [left,right,heap_mass,← U.edge_weight (o.first v).inj a.output,← mul_assoc]
  exact ⟨U.letters.factor_skip N.weight N.D _ a c.frozen_stop (N.nonzero v) (N.bounded v),
    a.draws_eq⟩

include U in
theorem skip_law (f : (V → ℕ) → ℝ≥0∞) :
    (∑' r : N.SkipWords o v, N.probability r.val * f (number r.val)) =
    N.D v * ∑' r : N.Histories o, if number r.val v = 1 then
      N.probability r.val * f (fun x => if x = v then 0 else number r.val x) else 0 := by
  let term (z : N.Unrooted × N.pieces.Heap) :=
    (∏ x, (N.D x)⁻¹) * (∏ e ∈ z.1.val, N.weight e) * mass (U.letters.q N.weight N.D) z.2 *
      f (fun x => if x = v then 0 else (z.2.queue x).length + 1)
  calc
    _ = N.D v * ∑' z : N.Unrooted × N.pieces.Height v 0, term (z.1,z.2.val) := by
      rw [← ENNReal.tsum_mul_left,← (U.skipPairs o v).tsum_eq]
      apply tsum_congr
      intro r
      obtain ⟨prob,count⟩ := U.skipped_data o v r
      rw [prob,mul_assoc]
      unfold term
      congr 3
      funext x
      rw [count]
      by_cases h : x = v
      · subst x
        rw [show (((U.skipPairs o v r).2.val.queue v).length) = 0 from
          (U.skipPairs o v r).2.property]
        simp
      · simp [h]
    _ = N.D v * ∑' z : N.Unrooted × N.pieces.Heap, if (z.2.queue v).length = 0 then
        term z else 0 := by
      rw [tsum_prod',tsum_prod']
      congr 1
      apply tsum_congr
      intro b
      have h := tsum_subtype {H : N.pieces.Heap | (H.queue v).length = 0}
        (fun H => term (b,H))
      refine h.trans (tsum_congr ?_)
      intro H
      simp only [Set.indicator,Set.mem_ofPred_eq]
    _ = _ := by
      rw [← (U.pairs o).tsum_eq]
      congr 1
      apply tsum_congr
      intro r
      have h := U.joint o (U.pairs o r).1 (U.pairs o r).2
      rw [Prod.mk.eta,Equiv.symm_apply_apply] at h
      simp only [U.counts o,h,term,Nat.add_eq_right]

set_option pp.fullNames true
#print axioms Forest.Network.Undirected.skip_law
end Undirected
end
end Forest.Network
