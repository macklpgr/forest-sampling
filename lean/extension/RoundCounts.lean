import RoundHit
import CountCoefficients

/-! The first-round count at a distinct vertex is a mixture of zero
and the full geometric law. This strengthens the vertex occupation mean. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network Pin
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
  (o : Order V) (i v : V)

def hitWeight (r : G.network.FirstRound o v) :=
  if 0 < number r.val i then G.network.probability r.val else 0

theorem hit_transform (ne : i ≠ v) (a : ℝ≥0∞) (fa : a ≠ ⊤) :
    (∑' r : G.network.FirstRound o v, G.hitWeight o i v r *
      response (G.network.D i) a (number r.val i)) =
    ∑' r : G.network.Histories o, G.connection i v * G.network.probability r.val *
      response (G.network.D i) a (number r.val i) := by
  let missed := ∑' r : G.network.FirstRound o v, if number r.val i = 0 then
      G.network.probability r.val else 0
  let whole := ∑' r : G.network.Histories o, G.network.probability r.val *
    response (G.network.D i) a (number r.val i)
  have norm : (1+a)*whole = 1 := by
    simpa only [whole,pairTransform,add_zero,mul_one,mul_zero,zero_mul,response_zero] using
      G.pair_transform i v a 0 o ne fa (by simp)
  have h : missed + G.connection i v = 1 := G.round_miss o i v ne
  have ft : missed ≠ ⊤ := by
    intro bad; rw [bad,top_add] at h; exact ENNReal.one_ne_top h.symm
  have split : missed + (∑' r : G.network.FirstRound o v, G.hitWeight o i v r *
      response (G.network.D i) a (number r.val i)) = G.roundTransform o i v a := by
    unfold missed roundTransform
    rw [← tsum_add]
    apply tsum_congr
    intro r
    unfold hitWeight
    cases number r.val i <;> simp [response]
  have finite : a/(1+a)*G.connection i v ≠ ⊤ := by
    apply ENNReal.mul_ne_top _ (G.connection_finite i v)
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top fa (by simp)
  apply (ENNReal.add_right_inj ft).mp
  apply (ENNReal.add_left_inj finite).mp
  rw [split,G.round_transform o i v a ne fa,add_assoc]
  simp only [mul_assoc (G.connection i v),ENNReal.tsum_mul_left]
  change 1 = missed + (G.connection i v * whole + a/(1+a)*G.connection i v)
  have e : (1+a)⁻¹ = whole := (ENNReal.eq_inv_of_mul_eq_one_left
    ((mul_comm ..).trans norm)).symm
  rw [div_eq_mul_inv,e,mul_comm (a*whole),← mul_add,← one_add_mul, norm,mul_one,h]

/-- Positive first-round count masses, without dividing by the hit
probability. Valid also when no positive-weight path reaches i. -/
theorem first_round_geometric_of_ne (ne : i ≠ v) (n : ℕ) :
    (∑' r : G.network.FirstRound o v, if number r.val i = n+1 then
      G.network.probability r.val else 0) =
    G.connection i v * ((1 - (G.network.D i)⁻¹)^n * (G.network.D i)⁻¹) := by
  have fw : (∑' r, G.hitWeight o i v r) ≠ ⊤ := by
    unfold hitWeight
    rw [G.first_round_hit o i v ne]
    exact G.connection_finite i v
  have fu : (∑' r : G.network.Histories o, G.connection i v * G.network.probability r.val) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left,G.network.normalized,mul_one]
    exact G.connection_finite i v
  have eq := coefficients (G.hitWeight o i v) (fun r => number r.val i) (G.network.D i) (n+1)
    (fun r : G.network.Histories o => G.connection i v * G.network.probability r.val)
    (fun r => number r.val i) fw fu (G.network.nonzero i) (G.network.bounded i)
    (fun k => G.hit_transform o i v ne k (by simp))
  rw [← G.undirected.geometric o i n,← ENNReal.tsum_mul_left]
  unfold coefficient at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply tsum_congr
    intro r
    by_cases h : number r.val i = n+1 <;> simp [h,hitWeight]
  · apply tsum_congr
    intro r
    by_cases h : number r.val i = n+1 <;> simp [h]

/-- The same formula covers the starting vertex. Its skipped count is zero. -/
theorem first_round_geometric (n : ℕ) :
    (∑' r : G.network.FirstRound o v, if number r.val i = n+1 then
      G.network.probability r.val else 0) =
    G.connection i v * ((1 - (G.network.D i)⁻¹)^n * (G.network.D i)⁻¹) := by
  by_cases ne : i = v
  · subst i
    let f (w : Tape V E) : ℝ≥0∞ := if number w v = n+1 then 1 else 0
    have split (a : G.network.FirstRound o v) (r : G.network.SkipWords o v) :
        f (a.val ++ r.val) = f a.val * 1 := by
      have h := (G.undirected.skipped_data o v r).2 v
      have z : number r.val v = 0 := by
        rw [h,show ((G.undirected.skipPairs o v r).2.val.queue v).length = 0 from
          (G.undirected.skipPairs o v r).2.property]
        simp
      have add : number (a.val ++ r.val) v = number a.val v + number r.val v := by
        simp [number]
      simp only [f,add,z,add_zero,mul_one]
    have eq := G.network.round_product o v f (fun _ => 1) f split
    rw [G.connection_self,one_mul,← G.undirected.geometric (o.first v) v n]
    simpa only [f,mul_ite,mul_one,mul_zero,G.network.skip_total] using eq.symm
  · exact G.first_round_geometric_of_ne o i v ne n

set_option pp.fullNames true
#print axioms Forest.Multigraph.first_round_geometric
end
end Forest.Multigraph
