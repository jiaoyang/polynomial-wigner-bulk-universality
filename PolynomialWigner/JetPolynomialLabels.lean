import PolynomialWigner.HighMomentMonomials

/-! Derivatives use only the original finite trace family. -/
noncomputable section
namespace PolynomialWigner
namespace JetPolynomial
variable {ι : Type*}

def UsesLabels (P : JetPolynomial ι) (s : List ι) : Prop :=
  ∀ t ∈ P, ∀ f ∈ t.2, f.label ∈ s

theorem usesLabels_constant (c : ℂ) (s : List ι) : UsesLabels (constant c) s := by
  intro t ht f hf
  simp only [constant,List.mem_singleton] at ht
  subst t
  simp at hf

theorem usesLabels_atom (i : ι) (b : Bool) (s : List ι) (hi : i ∈ s) : UsesLabels (atom i b) s := by
  intro t ht f hf
  simp only [atom,List.mem_singleton] at ht
  subst t
  simp only [List.mem_singleton] at hf
  subst f
  exact hi

theorem UsesLabels.append {P Q : JetPolynomial ι} {s : List ι}
    (hP : UsesLabels P s) (hQ : UsesLabels Q s) : UsesLabels (P++Q) s := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hP t h
  · exact hQ t h

theorem UsesLabels.mul {P Q : JetPolynomial ι} {s : List ι}
    (hP : UsesLabels P s) (hQ : UsesLabels Q s) : UsesLabels (mul P Q) s := by
  intro t ht f hf
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp hf with h | h
  · exact hP p hp f h
  · exact hQ q hq f h

theorem UsesLabels.power {P : JetPolynomial ι} {s : List ι}
    (hP : UsesLabels P s) (m : ℕ) : UsesLabels (power P m) s := by
  induction m with
  | zero => exact usesLabels_constant 1 s
  | succ m ih => exact hP.mul ih

theorem usesLabels_sum (l : List (JetPolynomial ι)) (s : List ι)
    (hl : ∀ P ∈ l, UsesLabels P s) : UsesLabels (sum l) s := by
  induction l with
  | nil => intro t ht; simp [sum] at ht
  | cons P l ih => exact (hl P List.mem_cons_self).append (ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)))

theorem usesLabels_coefficientMoment (i : ι) (l : List ι) (m : ℕ) :
    UsesLabels (coefficientMoment i l m) (none::(i::l).map some) := by
  apply (usesLabels_atom none false _ List.mem_cons_self).mul
  apply (usesLabels_atom (some i) true _ (by simp)).mul
  apply UsesLabels.power
  apply (usesLabels_constant 1 _).append
  apply usesLabels_sum
  intro P hP
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hP
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hj
  exact (usesLabels_atom (some j) false _ (by simp [hj])).mul
    (usesLabels_atom (some j) true _ (by simp [hj]))

/-- Label preservation in the exact monomial derivative expansion. -/
theorem UsesLabels.mixed {P : JetPolynomial ι} {s : List ι}
    (hP : UsesLabels P s) (q : ℕ × ℕ) : UsesLabels (mixed P q) s := by
  intro t ht f hf
  obtain ⟨u,hu,hc,hl,ho⟩ := mem_mixed q ht
  have hh : f.label ∈ u.2.map JetFactor.label := hl ▸ List.mem_map.mpr ⟨f,hf,rfl⟩
  obtain ⟨g,hg,he⟩ := List.mem_map.mp hh
  rw [← he]
  exact hP u hu g hg

/-- Every scalar trace appearing in any differentiated high-moment term
belongs to the original finite family, including the distinguished trace. -/
theorem coefficientMoment_mixed_trace_label (i : ι) (l : List ι) (m : ℕ) (q : ℕ × ℕ)
    (t : ℂ × JetMonomial (Option ι)) (ht : t ∈ mixed (coefficientMoment i l m) q)
    (f : JetFactor (Option ι)) (hf : f ∈ t.2) (j : ι) (hj : f.label = some j) : j ∈ i::l := by
  have hh := (usesLabels_coefficientMoment i l m).mixed q t ht f hf
  simpa only [hj,List.mem_cons,Option.some_ne_none,List.mem_map,Option.some.injEq,false_or,exists_eq_right] using hh

end JetPolynomial
end PolynomialWigner
