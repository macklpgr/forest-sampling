import PinComponents
import Mathlib.Tactic.Ring

/-! A two-vertex specialization of the joint generating function. Working
with nonnegative terms keeps all intermediate probability sums meaningful
before any bound on the mixed moment is known. -/
namespace Forest.Multigraph
noncomputable section
open Classical Network
open scoped ENNReal
variable {V E : Type} (G : Multigraph V E) (i j : V) (a b : ℝ≥0∞)

namespace Pin

def pair (x : V) := (if x = i then a else 0) + (if x = j then b else 0)

theorem pair_finite (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x : V) : pair i j a b x ≠ ⊤ := by
  unfold pair
  apply ENNReal.add_ne_top.mpr
  constructor <;> split <;> simp_all

variable [Fintype V]

theorem component_sum (s : Finset E) (c : G.Component s) :
    (∑ x : G.Member s c, if x.val = i then a else 0) =
      if G.component s i = c then a else 0 := by
  by_cases h : G.component s i = c
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem (⟨i,h⟩ : G.Member s c) (Finset.mem_univ _)]
    · simp
    · intro x _ ne
      exact ite_eq_right (fun e => ne (Subtype.ext e))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    apply ite_eq_right
    intro e
    exact h ((congrArg (G.component s) e.symm).trans x.property)

theorem component_pair (s : Finset E) :
    (∏ c : G.Component s, (1 + ∑ x : G.Member s c, pair i j a b x.val)) +
      (if G.network.Linked s i j then a*b else 0) = (1+a)*(1+b) := by
  simp only [pair,Finset.sum_add_distrib,component_sum,← G.same_component]
  by_cases h : G.component s i = G.component s j
  · rw [h,ite_eq_left rfl,Finset.prod_eq_single_of_mem (G.component s j) (Finset.mem_univ _)]
    · simp only [↓reduceIte]; ring
    · intro c _ ne
      simp [Ne.symm ne]
  · rw [ite_eq_right h,add_zero]
    have factor (c : G.Component s) :
        1 + ((if G.component s i = c then a else 0) + (if G.component s j = c then b else 0)) =
        (if G.component s i = c then 1+a else 1) * (if G.component s j = c then 1+b else 1) := by
      by_cases hi : G.component s i = c
      · subst c; simp [Ne.symm h]
      · by_cases hj : G.component s j = c <;> simp [hi,hj]
    simp only [factor,Finset.prod_mul_distrib]
    simp

end Pin

variable [Fintype V] [Fintype E]

def linkedWeight :=
  ∑ f : G.network.Unrooted, if G.network.Linked f.val i j then
      (∏ e ∈ f.val, G.network.weight e) else 0

def connection := G.linkedWeight i j / G.network.partition

theorem pair_partition :
    G.componentPartition (Pin.pair i j a b) + a*b*G.linkedWeight i j =
      (1+a)*(1+b)*G.network.partition := by
  unfold componentPartition linkedWeight Network.partition
  rw [tsum_fintype,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Pin.component_pair G i j a b f.val,add_mul]
  by_cases h : G.network.Linked f.val i j <;> simp only [h,↓reduceIte,mul_zero,zero_mul] <;> ring

theorem zero_partition :
    G.componentPartition (fun _ => 0) = G.network.partition := by
  simp [componentPartition,Network.partition,tsum_fintype]

theorem connection_output (o : Order V) :
    (∑' r : G.network.Histories o, if G.network.Linked (G.network.out o r.val) i j then
      G.network.probability r.val else 0) = G.connection i j := by
  have h := G.marked_transform o (fun _ => 0) (by simp)
    (fun s => if G.network.Linked s i j then 1 else 0)
  rw [G.pinned_partition,G.zero_partition,tsum_fintype (β := G.network.Unrooted)] at h
  have self (x) := ENNReal.div_self (G.network.nonzero x) (G.network.bounded x)
  simpa only [add_zero,self,one_pow,Finset.prod_const_one,ite_mul,one_mul,zero_mul,mul_one,
    connection,linkedWeight] using h

namespace Pin

def response (D a : ℝ≥0∞) (n : ℕ) := (D / (D+a)) ^ n

omit [Fintype V] in
theorem response_zero (x : V) (n : ℕ) : response (G.network.D x) 0 n = 1 := by
  rw [response,add_zero,ENNReal.div_self (G.network.nonzero x) (G.network.bounded x),one_pow]

theorem pair_prod (ne : i ≠ j) (n : V → ℕ) :
    (∏ x, (G.network.D x / (G.network.D x + pair i j a b x)) ^ n x) =
      response (G.network.D i) a (n i) * response (G.network.D j) b (n j) := by
  have splitAt (x : V) : (G.network.D x / (G.network.D x + pair i j a b x)) ^ n x =
      (if i = x then response (G.network.D i) a (n i) else 1) *
      (if j = x then response (G.network.D j) b (n j) else 1) := by
    by_cases hi : x = i
    · subst x; simp [pair,ne,Ne.symm ne,response]
    by_cases hj : x = j
    · subst x; simp [pair,ne,Ne.symm ne,response]
    · simp [pair,hi,hj,Ne.symm hi,Ne.symm hj,
        ENNReal.div_self (G.network.nonzero x) (G.network.bounded x)]
  simp only [splitAt,Finset.prod_mul_distrib]
  simp

end Pin

open Pin

def pairTransform (o : Order V) :=
  ∑' r : G.network.Histories o, G.network.probability r.val *
    (response (G.network.D i) a (number r.val i) * response (G.network.D j) b (number r.val j))

theorem pair_transform (o : Order V) (ne : i ≠ j) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (1+a)*(1+b)*G.pairTransform i j a b o =
      1 + a*b*G.connection i j * G.pairTransform i j a b o := by
  have ratio : G.pairTransform i j a b o = G.network.partition /
      G.componentPartition (pair i j a b) := by
    simp only [pairTransform,← pair_prod G i j a b ne]
    exact G.joint_generating_function _ o (pair_finite i j a b ha hb)
  have z : G.network.partition ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one G.network.partition_pos)
  have fin := G.network.partition_finite
  have ok := G.pinned_partition _ (pair_finite i j a b ha hb)
  have nz : G.componentPartition (pair i j a b) ≠ 0 := by
    rw [← ok]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Network.partition_pos _))
  have ft : G.componentPartition (pair i j a b) ≠ ⊤ := by
    rw [← ok]; exact Network.partition_finite _
  rw [ratio,connection,mul_assoc (a*b),ENNReal.div_mul_div_cancel z fin]
  rw [← mul_div_assoc,← G.pair_partition i j a b,ENNReal.add_div,ENNReal.div_self nz ft,
    mul_div_assoc]

set_option pp.fullNames true
#print axioms Forest.Multigraph.pair_transform
#print axioms Forest.Multigraph.connection_output
end
end Forest.Multigraph
