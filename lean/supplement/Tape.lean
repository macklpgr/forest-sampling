import Travel

namespace Forest.Pieces.Turns
noncomputable section
open Classical
variable {V C : Type} {P : Pieces V C} {A : P.Turns} {F : ForestMap V}
  {D : V → Prop} {ss p d u : List V} {l : List C} {c : C}
  {out out' : List (V × Option C)}

theorem before {x : V} {a b k t : List V} (ha : x ∉ a) (hb : x ∉ b)
    (eq : a ++ x::k = b ++ x::t) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons v b =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at eq
      exact (hb (by simp [eq.1])).elim
  | cons v a ih =>
    cases b with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at eq
      exact (ha (by simp [eq.1])).elim
    | cons w b =>
      simp only [List.cons_append,List.cons.injEq] at eq
      exact congr (congrArg List.cons eq.1) (ih (fun h =>
        ha (List.mem_cons_of_mem _ h)) (fun h => hb (List.mem_cons_of_mem _ h)) eq.2)

theorem Travel.unique (h : A.Travel F D ss l p out)
    (k : A.Travel F D ss l p out') : out = out' := by
  induction h generalizing out' with
  | done => cases k; rfl
  | save clean path nd rep _ _ ih =>
    cases k with
    | save _ b n m _ _ =>
      obtain ⟨eq,_⟩ := path.unique b rep m nd n
      rw [List.append_cancel_left eq, ih (by assumption)]
    | erase seen => exact (not_clean seen clean).elim
  | @erase D s ss c l p d u y t out seen a n e _ _ _ _ ih =>
    cases k with
    | save clean => exact (not_clean seen clean).elim
    | @erase _ _ _ _ _ _ d' u' y' t' _ _ b n' e' _ _ _ k =>
      obtain ⟨eq,rfl⟩ := a.unique b (by rw [e]; simp) (by rw [e']; simp) n n'
      have hu : y ∉ u := fun h =>
        (List.nodup_append.mp (e ▸ n : (u++y::t).Nodup)).2.2 _ h y (by simp) rfl
      have hv : y ∉ u' := fun h =>
        (List.nodup_append.mp (e' ▸ n' : (u'++y::t').Nodup)).2.2 _ h y (by simp) rfl
      have := before hu hv (e.symm.trans (eq.trans e'))
      subst u'
      rw [List.append_cancel_left eq,ih k]

def marks (v : V) (out : List (V × Option C)) : List (Option C) :=
  out.flatMap (fun z => if z.1 = v then [z.2] else [])

@[simp] theorem marks_append (v : V) (out out' : List (V × Option C)) :
    marks v (out++out') = marks v out ++ marks v out' := by simp [marks]

theorem marks_read (v : V) (nd : p.Nodup) :
    marks v (read P l p) = if v ∈ p then [(P.trace l v).head?] else [] := by
  induction p with
  | nil => simp [marks,read]
  | cons a p ih =>
    rw [List.nodup_cons] at nd
    change (if a = v then [(P.trace l a).head?] else []) ++ marks v (read P l p) = _
    rw [ih nd.2]
    by_cases ev : a = v
    · subst a; simp [nd.1]
    · simp [ev,Ne.symm ev]

theorem read_append (P : Pieces V C) (l : List C) (p d : List V) :
    read P l (p++d) = read P l p ++ read P l d := List.map_append

/-- An ordered identity, stronger than the count identity. Every waiting
departure occurs just once, in the correct place in the vertex queue. -/
theorem Travel.conserve (h : A.Travel F D ss l p out) (v : V) :
    marks v (read P l p) ++ marks v out =
    (P.trace l v).map some ++ (if D v then [] else [none]) := by
  induction h with
  | done all => simp [marks,read,all v]
  | @save D s ss l p d x out clean path nd rep free _ ih =>
    have eq : p ++ active D d = active D (p++d) := by
      have hp : active D p = p := List.filter_eq_self.mpr (by
        intro z e; simpa using free z e)
      unfold active at *
      rw [List.filter_append, hp]
    have full := (clean.walk path).full rep v
    have active_mem : v ∈ active D (p++d) ↔ Visits F.next s v ∧ ¬D v := by
      unfold active
      rw [List.mem_filter, full]
      simp
    have ih' : marks v out =
        (P.trace l v).map some ++ (if D v ∨ Visits F.next s v then [] else [none]) := by
      by_cases e : D v ∨ Visits F.next s v <;> simpa [read,marks,e] using ih
    rw [marks_append, ← List.append_assoc, ← marks_append, ← read_append,eq,
      marks_read v (p:=active D (p++d)) (nd.filter _),ih']
    by_cases hv : Visits F.next s v
    · by_cases hd : D v <;> simp [active_mem,hv,hd,clean.clear hv]
    · simp [active_mem,hv]
  | @erase D s ss c l p d u y t out _ _ nd e _ supp keep _ ih =>
    have nu := (List.nodup_append.mp (e ▸ nd : (u++y::t).Nodup)).1
    rw [marks_append, ← List.append_assoc, ← marks_append, ← read_append, marks_read v nd]
    rw [marks_read v nu] at ih
    by_cases hv : P.hits c v
    · have hit := (supp v).mpr hv
      have hu : v ∉ u := fun h =>
        (List.nodup_append.mp (e ▸ nd : (u++y::t).Nodup)).2.2 _ h _ hit rfl
      have m : v ∈ p++d := by rw [e]; exact List.mem_append_right _ hit
      simp only [hu,↓reduceIte,List.nil_append] at ih
      simp [m,hv,ih]
    · have m : v ∈ p++d ↔ v ∈ u := by rw [e,List.mem_append,supp]; simp [hv]
      simpa only [m,P.no hv] using ih

theorem Travel.count (h : A.Travel F D ss l [] out) (v : V) :
    (marks v out).length = (P.trace l v).length + (if D v then 0 else 1) := by
  have a := congrArg List.length (h.conserve v)
  by_cases hv : D v <;> simpa [read,marks,hv] using a

end
end Forest.Pieces.Turns
