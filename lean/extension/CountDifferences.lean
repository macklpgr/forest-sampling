import CountLimits

/-! Two exact finite differences, before taking limits. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network Pin
open scoped ENNReal

namespace Pin

theorem first_difference {a b c x y z : ℝ≥0∞} (na : a ≠ 0) (fa : a ≠ ⊤)
    (h : (1+a)*(1+b)*x = 1 + a*b*c*x) (h0 : (1+b)*z = 1)
    (split : x + a*y = z) :
    (1+a)*(1+b)*y + b*c*x = 1 := by
  apply (ENNReal.mul_right_inj na fa).mp
  apply (ENNReal.add_right_inj ENNReal.one_ne_top).mp
  calc
    _ = (1 + a*b*c*x) + (1+a)*(1+b)*(a*y) := by ring
    _ = _ := by rw [← h,← mul_add,split,mul_assoc,h0,mul_one,mul_one]

theorem second_difference {a b c x y z w : ℝ≥0∞} (nb : b ≠ 0) (fb : b ≠ ⊤)
    (h : (1+a)*(1+b)*y + b*c*x = 1) (h0 : (1+a)*w = 1)
    (split : y + b*z = w) :
    (1+a)*(1+b)*z = 1 + c*x := by
  have ft : (1+a)*(1+b)*y ≠ ⊤ := by
    intro e
    rw [e,top_add] at h
    exact ENNReal.one_ne_top h.symm
  apply (ENNReal.mul_right_inj nb fb).mp
  apply (ENNReal.add_right_inj ft).mp
  calc
    _ = (1+a)*(1+b)*(y+b*z) := by ring
    _ = 1+b := by rw [split,mul_comm (1+a),mul_assoc,h0,mul_one]
    _ = _ := by conv_lhs => lhs; rw [← h]
                ring

end Pin

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
  (o : Order V) (i j : V) (a b : ℝ≥0∞)

def firstSlope :=
  ∑' r : G.network.Histories o, G.network.probability r.val *
    (slope (G.network.D i) a (number r.val i) * response (G.network.D j) b (number r.val j))

def mixedSlope :=
  ∑' r : G.network.Histories o, G.network.probability r.val *
    (slope (G.network.D i) a (number r.val i) * slope (G.network.D j) b (number r.val j))

theorem first_slope (ne : i ≠ j) (na : a ≠ 0) (fa : a ≠ ⊤) (fb : b ≠ ⊤) :
    (1+a)*(1+b)*G.firstSlope o i j a b + b*G.connection i j*G.pairTransform i j a b o = 1 := by
  apply first_difference na fa (G.pair_transform i j a b o ne fa fb)
    (z := G.pairTransform i j 0 b o)
  · simpa only [add_zero,one_mul,zero_mul] using
      G.pair_transform i j 0 b o ne (by simp) fb
  · unfold firstSlope pairTransform
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    apply tsum_congr
    intro r
    rw [response_zero,mul_left_comm a,← mul_add,← mul_assoc a,← add_mul,
      split_response (G.network.nonzero _) (G.network.bounded _) fa]

theorem mixed_slope (ne : i ≠ j) (na : a ≠ 0) (fa : a ≠ ⊤)
    (nb : b ≠ 0) (fb : b ≠ ⊤) :
    (1+a)*(1+b)*G.mixedSlope o i j a b =
      1 + G.connection i j * G.pairTransform i j a b o := by
  apply second_difference nb fb (G.first_slope o i j a b ne na fa fb)
    (w := G.firstSlope o i j a 0)
  · simpa only [add_zero,mul_one,zero_mul] using G.first_slope o i j a 0 ne na fa (by simp)
  · unfold firstSlope mixedSlope
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    apply tsum_congr
    intro r
    rw [response_zero,mul_left_comm b,← mul_add,mul_left_comm b,← mul_add,
      split_response (G.network.nonzero _) (G.network.bounded _) fb]

end
end Forest.Multigraph
