import CountMoment
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! The covariance as a convergent sum of centered products over raw histories. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network
open scoped ENNReal

theorem Pin.real_sum {α : Type} {f : α → ℝ≥0∞} {x : ℝ≥0∞}
    (sum : ∑' u, f u = x) (ft : x ≠ ⊤) :
    HasSum (fun u => (f u).toReal) x.toReal := by
  subst x
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ft)]
  exact ENNReal.hasSum_toReal ft

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
  (o : Order V) (i j : V)

theorem connection_le_one : G.connection i j ≤ 1 := by
  let q := Order.defaultOrder V
  rw [← G.connection_output i j q,← G.network.normalized q]
  apply tsum_le_tsum
  intro r
  dsimp only
  split <;> simp

theorem connection_finite : G.connection i j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (G.connection_le_one i j)

theorem real_mean :
    HasSum (fun r : G.network.Histories o =>
      (number r.val i : ℝ) * (G.network.probability r.val).toReal) (G.network.D i).toReal := by
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast] using
    Pin.real_sum (G.undirected.expectation o i) (G.network.bounded i)

/-- Section 3. The sum defining the covariance converges and equals the
product of the two rates times the forest connection probability. -/
theorem count_covariance (ne : i ≠ j) :
    HasSum (fun r : G.network.Histories o =>
      (G.network.probability r.val).toReal *
        ((number r.val i : ℝ) - (G.network.D i).toReal) *
        ((number r.val j : ℝ) - (G.network.D j).toReal))
      ((G.network.D i).toReal * (G.network.D j).toReal * (G.connection i j).toReal) := by
  have mass := Pin.real_sum (G.network.normalized o) ENNReal.one_ne_top
  have ft := G.connection_finite i j
  have prod := Pin.real_sum (G.count_product o i j ne)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (G.network.bounded i) (G.network.bounded j))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ft⟩))
  simp only [ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.one_ne_top ft,ENNReal.toReal_one,
    ENNReal.toReal_natCast] at mass prod
  let u := (G.network.D i).toReal
  let v := (G.network.D j).toReal
  have center := ((prod.sub ((G.real_mean o i).mul_right v)).sub
    ((G.real_mean o j).mul_right u)).add (mass.mul_right (u*v))
  have eq : u*v*(1+(G.connection i j).toReal) - u*v - v*u + 1*(u*v) =
      u*v*(G.connection i j).toReal := by ring
  rw [← eq]
  apply center.congr_fun
  intro r
  dsimp only [u,v]
  ring

set_option pp.fullNames true
#print axioms Forest.Multigraph.count_covariance
end
end Forest.Multigraph
