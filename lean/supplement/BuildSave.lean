import Catalogue

namespace Forest.Network
noncomputable section
open Classical
open Pieces Pieces.Turns
variable {V E C : Type} {N : Network V E} {P : Pieces V C}
    {A : P.Turns} {L : A.Letters E} {F : ForestMap V} {par : V → Option E}
    {D : V → Prop} {s x y : V} {ss p : List V} {w u : Tape V E}

theorem Build.skip [Fintype V] (old : D s) (h : N.Build L D ss [] none w) :
    N.Build L D (s::ss) [] none w := by
  obtain ⟨saved,l,plan,g⟩ := h
  refine ⟨saved,l,.skip old plan,fun F f rank edge ord fit => ?_⟩
  have eq : (fun v => D v ∨ Visits F.next s v) = D := by
    funext v
    exact propext ⟨fun h => h.elim id (fun e => e.closed old ord.closed),Or.inl⟩
  have next := ord.next_start
  rw [eq] at next
  have tail := g F f rank edge next fit
  obtain ⟨d,x,path,nd,rep⟩ := Steps.extend (f:=F.next) (s:=s)
    (Finset.univ.toList) (by simp) (.nil _) (by simp) (by simp)
  have st : Starts (V:=V) none d := by
    refine ⟨?_,by simp⟩
    intro e; simp [e] at rep
  have silent : active D ([]++d) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have a := List.mem_filter.mp hv
    exact (of_decide_eq_true a.2) ((path.seen a.1).closed old ord.closed)
  have step := Blocks.save (A:=A) (F:=F) (S:=L.spelling f) (D:=D) (ss:=ss) (l:=l)
    (rest:=w) st path nd rep (by simp) (by rwa [eq])
  rw [newFinal,silent] at step
  exact step

theorem Build.stop (fresh : ¬ D s)
    (h : N.Build L (fun v => D v ∨ v = s) ss [] none w) :
    N.Build L D (s::ss) [] (some s) ((s,none)::w) := by
  obtain ⟨saved,l,plan,g⟩ := h
  refine ⟨(s,none)::saved,l,.stop fresh plan,fun F f rank edge ord fit => ?_⟩
  have pop : f s = none := fit (s,none) (by simp)
  have fixed : F.next s = s := by
    by_contra ne
    obtain ⟨e,he,_⟩ := (edge s).2 ne
    rw [pop] at he; contradiction
  have eq : (fun v => D v ∨ Visits F.next s v) = (fun v => D v ∨ v = s) := by
    funext v
    apply propext
    exact or_congr_right ⟨fun h => h.closed (T:=fun y => y=s) rfl
      (by intro a ha; rwa [ha]),by intro e; subst v; exact Visits.self ..⟩
  have next := ord.next_start
  rw [eq] at next
  have tail := g F f rank edge next (fun a ha => fit a (List.mem_cons_of_mem _ ha))
  have path : Steps F.next s ([]++[s]) s := by
    apply Steps.cons; rw [fixed]; exact .nil _
  have step := Blocks.save (A:=A) (F:=F) (S:=L.spelling f) (D:=D) (ss:=ss) (l:=l)
    (rest:=w) (tip:=some s) ⟨by simp,by simp⟩ path (by simp) (by simp)
    (by simp) (by rwa [eq])
  simpa [newFinal,active,fresh,Letters.spelling,pop] using step

theorem Build.attach [Fintype V] (walk : N.Chain s u y)
    (eq : u.map Prod.fst = p++[x]) (simple : (p++[x]).Nodup)
    (free : ∀ v ∈ p++[x], ¬ D v) (done : D y)
    (h : N.Build L (fun v => D v ∨ v ∈ p ∨ v = x) ss [] none w) :
    N.Build L D (s::ss) p (some x) (u++w) := by
  obtain ⟨saved,l,plan,g⟩ := h
  have nonempty : u ≠ [] := by intro e; simp [e] at eq
  have pl : N.Plan D (s::ss) (u++saved) := by
    apply Plan.attach walk nonempty (by rwa [eq]) (by rwa [eq]) done
    simpa [eq] using plan
  refine ⟨u++saved,l,pl,fun F f rank edge ord fit => ?_⟩
  have path := walk.follow edge fit.left
  rw [eq] at path
  have notin : y ∉ p++[x] := fun m => free y m done
  obtain ⟨d,z,ext,nd,rep⟩ := path.extend Finset.univ.toList (by simp) simple notin
  have frozen : active D d = [] := by
    obtain ⟨v,a,b⟩ := ext.divide
    have := Steps_end_eq a path
    subst v
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    have j := List.mem_filter.mp ht
    exact (of_decide_eq_true j.2) ((b.seen j.1).closed done ord.closed)
  have before : active D (p++[x]) = p++[x] :=
    List.filter_eq_self.mpr (by intro v hv;simpa using free v hv)
  have act : active D ((p++[x])++d) = p++[x] := by
    unfold active at *
    rw [List.filter_append,before,frozen,List.append_nil]
  have nextEq : (fun v => D v ∨ Visits F.next s v) =
      (fun v => D v ∨ v ∈ p ∨ v = x) := by
    rw [update ext rep,act];simp
  have next := ord.next_start
  rw [nextEq] at next
  have tail := g F f rank edge next fit.right
  have ew : (p++[x])++d = p++x::d := by simp
  rw [ew] at nd rep ext act
  have step := Blocks.save (A:=A) (F:=F) (S:=L.spelling f) (D:=D) (ss:=ss) (l:=l)
    (rest:=w) (tip:=some x) ⟨by simp,by simp⟩ ext nd rep
    (fun v hv => free v (by simp [hv])) (by rwa [nextEq])
  have word := fit.left.spelled
  rw [eq] at word
  rw [newFinal,act] at step
  change A.Blocks F (L.spelling f) D (s::ss) l p (some x) (spelled f (p++[x])++w) at step
  rwa [word] at step

end
end Forest.Network
