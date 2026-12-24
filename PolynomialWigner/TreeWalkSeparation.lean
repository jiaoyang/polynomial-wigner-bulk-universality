import PolynomialWigner.TreeWalkPotential

/-! Edge cuts in the leading walk. Discrete potentials separate the two
parts of a closed walk between the two visits to one edge. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- A finite sequence is constant across an interval whose successive
values agree. -/
theorem fin_sequence_eq_of_steps {α : Type*} {n : ℕ} (f : Fin (n+1) → α)
    (a b : Fin (n+1)) (hab : a≤b)
    (hstep : ∀j : Fin n, a.val≤j.val → j.val<b.val → f j.castSucc=f j.succ) :
    f a=f b := by
  induction b using Fin.induction with
  | zero =>
    have hz : (0:Fin (n+1)).val=0 := rfl
    have hh := Fin.le_def.mp hab
    have ha : a=0 := Fin.ext (by omega)
    subst a
    rfl
  | @succ b ih =>
    have hbs : b.succ.val=b.val+1 := rfl
    have hbc : b.castSucc.val=b.val := rfl
    by_cases heq : a=b.succ
    · rw [heq]
    · have hab' : a≤b.castSucc := by exact_mod_cast (show a.val≤b.val from by
        have hh := Fin.le_def.mp hab
        have hh' : a.val≠b.val+1 := fun h=>heq (Fin.ext h)
        omega)
      exact (ih hab' (fun j hja hjb=>hstep j hja (by omega))).trans
        (hstep b (Fin.le_def.mp hab') (by simp))

variable {α : Type*} [LinearOrder α]

/-- A zero increment across an unordered edge means its endpoint potentials agree. -/
theorem potential_step_eq {n : ℕ} (w : Fin (n+1) → α) (φ : α → ℤ)
    (e : α × α) (hφ : ∀f∈walkEdges w,φ f.2-φ f.1=if f=e then 1 else 0)
    (j : Fin n) (hj : orderedEdge (w j.castSucc) (w j.succ)≠e) :
    φ (w j.castSucc)=φ (w j.succ) := by
  have he : orderedEdge (w j.castSucc) (w j.succ)∈walkEdges w :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hh := hφ _ he
  rw [if_neg hj] at hh
  rcases le_total (w j.castSucc) (w j.succ) with h | h
  · simp only [orderedEdge,min_eq_left h,max_eq_right h] at hh
    omega
  · simp only [orderedEdge,min_eq_right h,max_eq_left h] at hh
    omega

/-- If one distinguished edge is absent between two positions, the edge-cut
potential agrees at those positions. -/
theorem potential_eq_of_edge_avoiding_interval {n : ℕ} (w : Fin (n+1) → α)
    (φ : α → ℤ) (e : α × α)
    (hφ : ∀f∈walkEdges w,φ f.2-φ f.1=if f=e then 1 else 0)
    (a b : Fin (n+1)) (hab : a≤b)
    (havoid : ∀j : Fin n,a.val≤j.val→j.val<b.val→
      orderedEdge (w j.castSucc) (w j.succ)≠e) :
    φ (w a)=φ (w b) :=
  fin_sequence_eq_of_steps (fun j=>φ (w j)) a b hab
    (fun j hja hjb=>potential_step_eq w φ e hφ j (havoid j hja hjb))

/-- In a leading walk each step has a unique distinct partner carrying the
same unordered edge. -/
theorem leading_walk_unique_partner {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) (i : Fin (2*m)) :
    ∃!j : Fin (2*m), j≠i ∧
      orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ) := by
  have hi : orderedEdge (w i.castSucc) (w i.succ)∈walkEdges w :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hc := leading_walk_edge_multiplicity w hg hv _ hi
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hc
  have his : i=a ∨ i=b := by
    have hmem : i∈Finset.univ.filter (fun j : Fin (2*m)=>
        orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ)) := by simp
    rw [hs] at hmem
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem
  rcases his with rfl | rfl
  · refine ⟨b,⟨hab.symm,?_⟩,?_⟩
    · have hmem : b∈Finset.univ.filter (fun j : Fin (2*m)=>
          orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ)) := by
        rw [hs]; simp
      exact (Finset.mem_filter.mp hmem).2
    · intro j hj
      have hmem : j∈Finset.univ.filter (fun j : Fin (2*m)=>
          orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ)) := by
        simp [hj.2]
      rw [hs] at hmem
      simpa only [Finset.mem_insert,Finset.mem_singleton,hj.1,false_or] using hmem
  · refine ⟨a,⟨hab,?_⟩,?_⟩
    · have hmem : a∈Finset.univ.filter (fun j : Fin (2*m)=>
          orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ)) := by
        rw [hs]; simp
      exact (Finset.mem_filter.mp hmem).2
    · intro j hj
      have hmem : j∈Finset.univ.filter (fun j : Fin (2*m)=>
          orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ)) := by
        simp [hj.2]
      rw [hs] at hmem
      simpa only [Finset.mem_insert,Finset.mem_singleton,hj.1,or_false] using hmem


/-- Constant endpoint potentials transfer across equal unordered edges. -/
theorem potential_eq_of_equal_orderedEdges (φ : α → ℤ) {a b c d : α}
    (he : orderedEdge a b=orderedEdge c d) (hab : φ a=φ b) (hcd : φ c=φ d) :
    φ a=φ c := by
  have hm := congrArg (fun e : α × α=>φ e.1) he
  rcases le_total a b with h | h <;> rcases le_total c d with g | g
  · simpa only [orderedEdge,min_eq_left h,min_eq_left g] using hm
  · simpa only [orderedEdge,min_eq_left h,min_eq_right g,← hcd] using hm
  · simpa only [orderedEdge,min_eq_right h,min_eq_left g,← hab] using hm
  · simpa only [orderedEdge,min_eq_right h,min_eq_right g,← hab,← hcd] using hm

/-- Edge pairs of a closed leading walk cannot cross. This is the actual
noncrossing assertion, derived from the two-point edge fibers and the
constructed cut potential. -/
theorem leading_walk_noncrossing {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1)
    (hc : w 0=w (Fin.last (2*m)))
    (i j q l : Fin (2*m)) (hij : i.val<j.val) (hjq : j.val<q.val) (hql : q.val<l.val)
    (hiq : orderedEdge (w q.castSucc) (w q.succ)=orderedEdge (w i.castSucc) (w i.succ))
    (hjl : orderedEdge (w l.castSucc) (w l.succ)=orderedEdge (w j.castSucc) (w j.succ)) :
    False := by
  let edge := fun t : Fin (2*m)=>orderedEdge (w t.castSucc) (w t.succ)
  let e := edge i
  obtain ⟨u,hu,hunique⟩ := leading_walk_unique_partner w hg hv i
  have hqi : q≠i := fun h=>by subst q; omega
  have hqu : q=u := hunique q ⟨hqi,hiq⟩
  have hfiber (t : Fin (2*m)) (ht : edge t=e) : t=i ∨ t=q := by
    by_cases hti : t=i
    · exact Or.inl hti
    · exact Or.inr ((hunique t ⟨hti,ht⟩).trans hqu.symm)
  have hje : edge j≠e := by
    intro he
    rcases hfiber j he with h | h <;> subst j <;> omega
  have hle : edge l≠e := by
    intro he
    rcases hfiber l he with h | h <;> subst l <;> omega
  obtain ⟨φ,hφ⟩ := maximal_walk_potential w
    (by rw [hv,leading_walk_edge_count w hg hv]) (fun f=>if f=e then 1 else 0)
  have hpre : φ (w 0)=φ (w i.castSucc) := by
    apply potential_eq_of_edge_avoiding_interval w φ e hφ 0 i.castSucc (Fin.zero_le _)
    intro t _ hti he
    rcases hfiber t he with h | h <;> subst t <;>
      simp only [Fin.coe_castSucc] at hti <;> omega
  have hpost : φ (w q.succ)=φ (w (Fin.last (2*m))) := by
    apply potential_eq_of_edge_avoiding_interval w φ e hφ q.succ (Fin.last (2*m)) (Fin.le_last _)
    intro t hqt _ he
    rcases hfiber t he with h | h <;> subst t <;>
      simp only [Fin.val_succ] at hqt <;> omega
  have hin : φ (w i.succ)=φ (w j.castSucc) := by
    apply potential_eq_of_edge_avoiding_interval w φ e hφ i.succ j.castSucc
      (Fin.le_def.mpr (by simp only [Fin.val_succ,Fin.coe_castSucc]; omega))
    intro t hit htj he
    rcases hfiber t he with h | h <;> subst t <;>
      simp only [Fin.val_succ,Fin.coe_castSucc] at hit htj <;> omega
  have hout : φ (w q.succ)=φ (w l.castSucc) := by
    apply potential_eq_of_edge_avoiding_interval w φ e hφ q.succ l.castSucc
      (Fin.le_def.mpr (by simp only [Fin.val_succ,Fin.coe_castSucc]; omega))
    intro t hqt _ he
    rcases hfiber t he with h | h <;> subst t <;>
      simp only [Fin.val_succ] at hqt <;> omega
  have hjlφ : φ (w l.castSucc)=φ (w j.castSucc) :=
    potential_eq_of_equal_orderedEdges φ hjl
      (potential_step_eq w φ e hφ l hle) (potential_step_eq w φ e hφ j hje)
  have hends : φ (w i.castSucc)=φ (w i.succ) :=
    hpre.symm.trans ((congrArg φ hc).trans
      (hpost.symm.trans (hout.trans (hjlφ.trans hin.symm))))
  have hei : e∈walkEdges w := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hh := hφ e hei
  rw [if_pos rfl] at hh
  rcases le_total (w i.castSucc) (w i.succ) with h | h
  · simp only [e,edge,orderedEdge,min_eq_left h,max_eq_right h] at hh
    omega
  · simp only [e,edge,orderedEdge,min_eq_right h,max_eq_left h] at hh
    omega

end PolynomialWigner
