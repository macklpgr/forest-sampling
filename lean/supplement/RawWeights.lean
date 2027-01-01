import Bijection
import Sampler

/-! Multiplication directly on the local instruction word. Erased blocks
can be nested. Multiplication is commutative, so insertion in the middle
of the word contributes exactly the product on the inserted letters. -/
namespace Forest.Pieces.Turns
noncomputable section
open Classical
open scoped ENNReal
variable {V C J B : Type} {P : Pieces V C} {A : P.Turns} {F : ForestMap V}
  {D : V → Prop} {ss p : List V} {l : List C} {tip : Option V}
  {S : Spelling V C J} {tape : List (V × J)}
  {G : B → ForestMap V} {R : B → Spelling V C J}

def price (f : V → J → ℝ≥0∞) (a : List (V × J)) :=
  (a.map (fun z => f z.1 z.2)).prod

theorem price_append (f : V → J → ℝ≥0∞) (a b : List (V × J)) :
    price f (a++b) = price f a * price f b := by simp [price]

theorem price_insert (f : V → J → ℝ≥0∞) (n : Nat) (a b : List (V × J)) :
    price f (insertCycle n a b) = price f a * price f b := by
  rw [insertCycle,price_append,price_append,mul_comm _ (price f a),mul_assoc,
    ← price_append,List.take_append_drop]

theorem tags_count (v : V) (t : List (V × Option C)) :
    (t.map Prod.fst).count v = (marks v t).length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a.1 = v
    · subst v; simp [marks] at ih ⊢; omega
    · simp [marks,h] at ih ⊢; exact ih

def StackRun.draws (r : A.StackRun G R ss D) (v : V) := (r.raw.map Prod.fst).count v

theorem StackRun.draws_tag (r : A.StackRun G R ss D) : r.draws = r.tag.draws := by
  funext v
  rw [StackRun.draws,r.sites,tags_count]
  rfl

theorem StackRun.draws_eq (r : A.StackRun G R ss D) (v : V) :
    r.draws v = (P.trace r.log v).length + if D v then 0 else 1 := by
  rw [r.draws_tag,r.tag.draws_eq]; rfl

def CorrectCycles (A : P.Turns) (S : Spelling V C J) (f : V → J → ℝ≥0∞) (q : C → ℝ≥0∞) :=
  ∀ c y t, (y::t).Nodup → Steps (A.next c) y (y::t) y →
    (∀ z, z ∈ y::t ↔ P.hits c z) → price f (S.cycle c y t) = q c

variable [Fintype V]

def forestPrice (S : Spelling V C J) (D : V → Prop) (f : V → J → ℝ≥0∞) :=
  ∏ v, if D v then 1 else f v (S.final v)

theorem support_product (f : V → ℝ≥0∞) (a : List V) (nd : a.Nodup) :
    (a.map f).prod = ∏ v, if v ∈ a then f v else 1 := by
  induction a with
  | nil => simp
  | cons x a ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp nd
    have e (v : V) : (if v ∈ x::a then f v else 1) =
        (if x = v then f v else 1) * (if v ∈ a then f v else 1) := by
      by_cases h : x = v
      · subst v; simp [hx]
      · simp [h,Ne.symm h]
    rw [List.map_cons,List.prod_cons,ih ha]
    simp only [e,Finset.prod_mul_distrib]
    simp

theorem save_product (S : Spelling V C J) (f : V → J → ℝ≥0∞) (D : V → Prop)
    {s x : V} (path : Steps F.next s p x) (nd : p.Nodup) (rep : x ∈ p) :
    price f (newFinal S D p) * forestPrice S (fun v => D v ∨ Visits F.next s v) f =
      forestPrice S D f := by
  unfold newFinal price forestPrice
  rw [List.map_map,support_product _ (active D p) (nd.filter _),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have e : v ∈ active D p ↔ Visits F.next s v ∧ ¬D v := by
    unfold active; rw [List.mem_filter,path.full rep]; simp
  by_cases a : D v <;> by_cases b : Visits F.next s v <;> simp [e,a,b]

theorem Blocks.price_eq (f : V → J → ℝ≥0∞) (q : C → ℝ≥0∞)
    (h : A.Blocks F S D ss l p tip tape) (cycles : A.CorrectCycles S f q) :
    price f tape = forestPrice S D f * (l.map q).prod := by
  induction h with
  | done all => simp [price,forestPrice,all]
  | save _ path nd rep _ _ ih =>
    rw [price_append,ih,← mul_assoc,save_product S f _ path nd rep]
  | @erase _ _ _ c _ _ _ u _ y t _ _ nd e loop supp _ _ ih =>
    have nt := (List.nodup_append.mp (e ▸ nd : (u++y::t).Nodup)).2.1
    rw [price_insert,cycles c y t nt loop supp,ih,List.map_cons,List.prod_cons,mul_left_comm]

theorem StackRun.price_eq (f : V → J → ℝ≥0∞) (q : C → ℝ≥0∞)
    (w : B → ℝ≥0∞) (cycles : ∀ b, A.CorrectCycles (R b) f q)
    (fin : ∀ b, forestPrice (R b) D f = w b) (r : A.StackRun G R ss D) :
    price f r.raw = r.tag.weight w q := by
  rw [r.history.price_eq f q (cycles _),fin]; rfl

end
end Forest.Pieces.Turns
