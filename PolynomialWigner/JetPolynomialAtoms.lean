import PolynomialWigner.JetPolynomialLabels

/-! Differentiation preserves labels together with their conjugation status. -/
noncomputable section
namespace PolynomialWigner
namespace JetMonomial
variable {ι : Type*}

def atomLabels (l : JetMonomial ι) : List (ι × Bool) :=
  l.map (fun f => (f.label,f.conjugated))

theorem atomLabels_differentiate {l s : JetMonomial ι} (b : Bool)
    (hs : s ∈ differentiate b l) : atomLabels s = atomLabels l := by
  induction l generalizing s with
  | nil => simp only [differentiate,List.not_mem_nil] at hs
  | cons a l ih =>
    simp only [differentiate,List.mem_cons,List.mem_map] at hs
    rcases hs with rfl | ⟨s,hs,rfl⟩
    · rfl
    · simpa only [atomLabels,List.map_cons] using congrArg ((a.label,a.conjugated) :: ·) (ih hs)

theorem totalOrder_le_order {l : JetMonomial ι} {f : JetFactor ι} (hf : f ∈ l) :
    f.totalOrder ≤ order l := by
  induction l with
  | nil => simp at hf
  | cons a l ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [order]; omega
    · have hh := ih hf
      simp only [order]; omega

end JetMonomial
namespace JetPolynomial
variable {ι : Type*}

theorem atomLabels_differentiate {P : JetPolynomial ι} {t : ℂ × JetMonomial ι}
    (b : Bool) (ht : t ∈ differentiate b P) :
    ∃ s ∈ P, t.2.atomLabels = s.2.atomLabels := by
  induction P with
  | nil => simp only [differentiate,List.not_mem_nil] at ht
  | cons s P ih =>
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact ⟨s,List.mem_cons_self,JetMonomial.atomLabels_differentiate b hu⟩
    · obtain ⟨u,hu,he⟩ := ih ht
      exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

theorem atomLabels_iterate {P : JetPolynomial ι} {t : ℂ × JetMonomial ι}
    (b : Bool) (n : ℕ) (ht : t ∈ (differentiate b)^[n] P) :
    ∃ s ∈ P, t.2.atomLabels = s.2.atomLabels := by
  induction n generalizing t with
  | zero => exact ⟨t,ht,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at ht
    obtain ⟨u,hu,he⟩ := atomLabels_differentiate b ht
    obtain ⟨s,hs,he'⟩ := ih hu
    exact ⟨s,hs,he.trans he'⟩

theorem atomLabels_mixed {P : JetPolynomial ι} {t : ℂ × JetMonomial ι}
    (q : ℕ × ℕ) (ht : t ∈ mixed P q) :
    ∃ s ∈ P, t.2.atomLabels = s.2.atomLabels := by
  obtain ⟨u,hu,he⟩ := atomLabels_iterate false q.1 ht
  obtain ⟨s,hs,he'⟩ := atomLabels_iterate true q.2 hu
  exact ⟨s,hs,he.trans he'⟩

/-- No conjugation can be introduced on the distinguished coefficient by
Leibniz differentiation. -/
theorem coefficientMoment_mixed_coefficient_unconjugated (i : ι) (l : List ι) (m : ℕ)
    (q : ℕ × ℕ) (t : ℂ × JetMonomial (Option ι))
    (ht : t ∈ mixed (coefficientMoment i l m) q)
    (f : JetFactor (Option ι)) (hf : f ∈ t.2) (hl : f.label = none) : f.conjugated = false := by
  obtain ⟨s,hs,he⟩ := atomLabels_mixed q ht
  have hm : (none,f.conjugated) ∈ s.2.atomLabels := by
    rw [←he]
    exact List.mem_map.mpr ⟨f,hf,by rw [hl]⟩
  obtain ⟨g,hg,hge⟩ := List.mem_map.mp hm
  have hgl : g.label = none := (Prod.mk.inj hge).1
  have hgc : g.conjugated = f.conjugated := (Prod.mk.inj hge).2
  unfold coefficientMoment mul at hs
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
  simp only [atom,List.mem_singleton] at ha
  subst a
  rcases List.mem_append.mp hg with hg | hg
  · simp only [List.mem_singleton] at hg
    subst g
    exact hgc.symm
  · have hb' := (usesLabels_coefficientMoment i l m)
    have hlabels : UsesLabels (traceMoment (some i) (l.map some) m) ((i::l).map some) := by
      apply (usesLabels_atom (some i) true _ (by simp)).mul
      apply UsesLabels.power
      apply (usesLabels_constant 1 _).append
      apply usesLabels_sum
      intro P hP
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hP
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hj
      exact (usesLabels_atom (some j) false _ (by simp [hj])).mul
        (usesLabels_atom (some j) true _ (by simp [hj]))
    have hh := hlabels b hb g hg
    simp only [hgl,List.mem_map,Option.some_ne_none,and_false,exists_false] at hh

end JetPolynomial
end PolynomialWigner
