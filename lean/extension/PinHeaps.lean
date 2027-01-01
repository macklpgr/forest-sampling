import PinGraph

/-! Lift the queues without changing their order. Multiplying by a factor at
each departure changes the erasure weights once per occupied vertex. -/
namespace Forest.Multigraph.Pin
noncomputable section
open Classical Network Pieces Pieces.Turns
open scoped ENNReal
variable {V E : Type} (G : Multigraph V E) (p : V → ℝ≥0∞) (hp : ∀ x, p x ≠ ⊤)

theorem trace_old (l : List G.network.Cycle) (x : V) :
    (G.pinned p hp).network.pieces.trace (l.map (liftCycle G p hp)) (some x) =
      (G.network.pieces.trace l x).map (liftCycle G p hp) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have same : (G.pinned p hp).network.pieces.hits (liftCycle G p hp c) (some x) ↔
        G.network.pieces.hits c x := hit ..
    by_cases h : G.network.pieces.hits c x
    · simp [h,same.mpr h,ih]
    · simp [h,mt same.mp h,ih]

theorem trace_none (l : List G.network.Cycle) :
    (G.pinned p hp).network.pieces.trace (l.map (liftCycle G p hp)) none = [] := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have miss : ¬ (G.pinned p hp).network.pieces.hits (liftCycle G p hp c) none :=
      fun h => h rfl
    simp [miss,ih]

theorem list_range (l : List (G.pinned p hp).network.Cycle)
    (h : (G.pinned p hp).network.pieces.trace l none = []) :
    ∃ t : List G.network.Cycle, t.map (liftCycle G p hp) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons d l ih =>
    have miss : ¬ (G.pinned p hp).network.pieces.hits d none := by
      intro hit
      simp [hit] at h
    rw [Pieces.no _ miss] at h
    obtain ⟨t,rfl⟩ := ih h
    obtain ⟨c,rfl⟩ := lift_range G p hp d (not_not.mp miss)
    exact ⟨c::t,rfl⟩

def liftHeap (H : G.network.pieces.Heap) :
    (G.pinned p hp).network.pieces.Height none 0 :=
  ⟨(G.pinned p hp).network.pieces.heap (H.word.map (liftCycle G p hp)),
    congrArg List.length (trace_none G p hp _)⟩

theorem lift_pack (l : List G.network.Cycle) :
    (liftHeap G p hp (G.network.pieces.heap l)).val =
      (G.pinned p hp).network.pieces.heap (l.map (liftCycle G p hp)) := by
  apply Pieces.eq_iff.mpr
  rintro (_|x)
  · rw [trace_none,trace_none]
  · rw [trace_old,trace_old,G.network.pieces.word_same l x]

def heapEquiv : G.network.pieces.Heap ≃ (G.pinned p hp).network.pieces.Height none 0 :=
  Equiv.ofBijective (liftHeap G p hp) (by
    constructor
    · intro h k eq
      have same := Pieces.eq_iff.mp (congrArg Subtype.val eq)
      rw [← h.pack,← k.pack]
      apply Pieces.eq_iff.mpr
      intro x
      have e := same (some x)
      rw [trace_old,trace_old] at e
      exact List.map_injective_iff.mpr (lift_injective G p hp) e
    · rintro ⟨H,h⟩
      have ht : (G.pinned p hp).network.pieces.trace H.word none = [] := by
        rw [Heap.word_trace]
        exact List.length_eq_zero_iff.mp h
      obtain ⟨t,eq⟩ := list_range G p hp _ ht
      refine ⟨G.network.pieces.heap t,Subtype.ext ?_⟩
      rw [lift_pack,eq,H.pack])

variable [Fintype V] [Fintype E]

def tilt (x : V) := G.network.D x / (G.network.D x + p x)

theorem scaled (x : V) : (G.network.D x)⁻¹ * tilt G p x =
    ((G.pinned p hp).network.D (some x))⁻¹ := by
  rw [rate,tilt,div_eq_mul_inv,← mul_assoc,
    ENNReal.inv_mul_cancel (G.network.nonzero x) (G.network.bounded x),one_mul]

def priceCycle (c : G.network.Cycle) :=
  G.undirected.letters.q G.network.weight G.network.D c

theorem scale_cycle (c : G.network.Cycle) :
    priceCycle (G.pinned p hp) (liftCycle G p hp c) =
    priceCycle G c * ∏ x, if G.network.pieces.hits c x then tilt G p x else 1 := by
  have miss : ¬ (G.pinned p hp).network.pieces.hits (liftCycle G p hp c) none :=
    fun h => h rfl
  have same (x) : (G.pinned p hp).network.pieces.hits (liftCycle G p hp c) (some x) ↔
      G.network.pieces.hits c x := hit ..
  have arrow (x) (h : G.network.pieces.hits c x) :
      (G.pinned p hp).undirected.letters.arrow (liftCycle G p hp c) (some x) =
        Sum.inl (G.undirected.letters.arrow c x) := by
    change (liftCycle G p hp c).arrow (some x) = Sum.inl (c.arrow x)
    apply Option.some.inj
    rw [← (liftCycle G p hp c).at_site ((same x).mpr h)]
    change (c.action x).map Sum.inl = some (.inl (c.arrow x))
    rw [c.at_site h]; rfl
  have flag : (G.pinned p hp).undirected.letters.flagged (liftCycle G p hp c) =
      (G.undirected.letters.flagged c).map Sum.inl := rfl
  unfold priceCycle Letters.q
  rw [flag]
  cases f : G.undirected.letters.flagged c with
  | none =>
    simp only [Option.map_none,Fintype.prod_option,miss,↓reduceIte,one_mul,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _
    by_cases h : G.network.pieces.hits c x
    · rw [ite_eq_left ((same x).mpr h),ite_eq_left h,ite_eq_left h,arrow x h,oldWeight,
        mul_assoc,scaled G p hp]
    · simp [h,mt (same x).mp h]
  | some e =>
    simp only [Option.map_some,Fintype.prod_option,miss,↓reduceIte,one_mul,
      oldWeight,mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro x _
    by_cases h : G.network.pieces.hits c x
    · rw [ite_eq_left ((same x).mpr h),ite_eq_left h,ite_eq_left h,scaled G p hp]
    · simp [h,mt (same x).mp h]

theorem scale_word (l : List G.network.Cycle) :
    ((l.map (liftCycle G p hp)).map (priceCycle (G.pinned p hp))).prod =
      (l.map (priceCycle G)).prod *
        ∏ x, (tilt G p x) ^ (G.network.pieces.trace l x).length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have add (x : V) :
        tilt G p x ^ (G.network.pieces.trace (c::l) x).length =
        (if G.network.pieces.hits c x then tilt G p x else 1) *
        tilt G p x ^ (G.network.pieces.trace l x).length := by
      by_cases h : G.network.pieces.hits c x <;> simp [h,pow_succ']
    simp only [List.map_cons,List.prod_cons,scale_cycle,ih,add,Finset.prod_mul_distrib]
    ac_rfl

theorem scale_heap (H : G.network.pieces.Heap) :
    mass (priceCycle (G.pinned p hp)) (heapEquiv G p hp H).val =
      mass (priceCycle G) H * ∏ x, tilt G p x ^ (H.queue x).length := by
  change mass _ ((G.pinned p hp).network.pieces.heap (H.word.map (liftCycle G p hp))) = _
  rw [heap_mass,scale_word]
  simp only [Heap.word_trace,mass]

end
end Forest.Multigraph.Pin
