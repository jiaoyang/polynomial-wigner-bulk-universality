import PolynomialWigner.FreeBertiniFamilies

/-! Free Bertini for noncomposite polynomials of degree at most two.  The
proof compares the quadratic coefficient tensors of two actual factorizations;
no centralizer or stable-association finiteness theorem is used. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace PolynomialWigner
variable {k : ℕ}

theorem exists_nonzero_linear_coefficient (p : NCPolynomial k)
    (hp : Nonconstant p) (hd : freeDegree p=1) :
    ∃ r : Fin k, freeCoefficients p [r] ≠ 0 := by
  obtain ⟨w,hw,hlen⟩ := exists_top_word p hp.ne_zero
  rw [hd] at hlen
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨r,hw⟩

/-- In degree at most one, proportional linear coefficients determine the
polynomial up to its explicit scalar constant. -/
theorem affine_eq_of_linear_coefficients (p q : NCPolynomial k)
    (hp : freeDegree p ≤ 1) (hq : freeDegree q ≤ 1) (s : ℂ)
    (h : ∀ r, freeCoefficients q [r] = s*freeCoefficients p [r]) :
    q=s • p+algebraMap ℂ (NCPolynomial k) (freeCoefficients q []-s*freeCoefficients p []) := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).injective
  apply Finsupp.ext
  intro w
  change List (Fin k) at w
  change freeCoefficients q w = (FreeAlgebra.equivMonoidAlgebraFreeMonoid (_+_)) w
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
  change freeCoefficients q w = s*freeCoefficients p w+freeCoefficients (algebraMap ℂ _ _) w
  rw [freeCoefficients_algebraMap]
  cases w with
  | nil => simp
  | cons r w =>
    cases w with
    | nil => simpa using h r
    | cons t w =>
      rw [freeCoefficients_eq_zero_of_degree_lt p (r::t::w) (by simp; omega),
        freeCoefficients_eq_zero_of_degree_lt q (r::t::w) (by simp; omega)]
      simp

theorem freeDegree_smul_add_scalar_le (p : NCPolynomial k) (s z : ℂ) :
    freeDegree (s • p+algebraMap ℂ (NCPolynomial k) z) ≤ freeDegree p := by
  classical
  apply Finset.sup_le
  intro w hw
  by_cases he : w=[]
  · simp [he]
  · apply length_le_freeDegree_of_mem_support
    apply Finsupp.mem_support_iff.mpr
    intro hz
    apply Finsupp.mem_support_iff.mp hw
    change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (_+_)) w=0
    simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
    change s*freeCoefficients p w+freeCoefficients (algebraMap ℂ _ z) w=0
    rw [hz,freeCoefficients_algebraMap]
    simp [Finsupp.single_apply,he,Ne.symm he]

/-- Equality of two nonzero rank-one coefficient tensors determines the two
linear factors up to reciprocal nonzero scalar multiples. -/
theorem rank_one_coefficients_proportional {ι : Type*}
    (a b c d : ι → ℂ) (ha : ∃ i, a i ≠ 0) (hb : ∃ j, b j ≠ 0)
    (h : ∀ i j, a i*b j=c i*d j) :
    ∃ s : ℂ, s ≠ 0 ∧ (∀ i, c i=s*a i) ∧ (∀ j, d j=s⁻¹*b j) := by
  obtain ⟨i,hai⟩ := ha
  obtain ⟨j,hbj⟩ := hb
  have hcdi : c i*d j ≠ 0 := by rw [← h i j]; exact mul_ne_zero hai hbj
  have hci : c i ≠ 0 := (mul_ne_zero_iff.mp hcdi).1
  have hdj : d j ≠ 0 := (mul_ne_zero_iff.mp hcdi).2
  let s := b j/d j
  have hs : s ≠ 0 := div_ne_zero hbj hdj
  have hca (i' : ι) : c i'=s*a i' := by
    dsimp [s]
    field_simp
    linear_combination -(h i' j)
  refine ⟨s,hs,hca,?_⟩
  intro j'
  have hh := h i j'
  rw [hca i] at hh
  apply (mul_left_cancel₀ (mul_ne_zero hs hai))
  calc
    (s*a i)*d j' = a i*b j' := hh.symm
    _ = (s*a i)*(s⁻¹*b j') := by field_simp <;> ring

/-- The affine factors of two quadratic scalar levels have proportional
linear parts, and hence differ by explicit affine changes. -/
theorem quadratic_level_factors_affine (p a b c d : NCPolynomial k) (z w : ℂ)
    (hp : freeDegree p ≤ 2) (ha : Nonconstant a) (hb : Nonconstant b)
    (hc : Nonconstant c) (hd : Nonconstant d)
    (hab : p-algebraMap ℂ (NCPolynomial k) z=a*b)
    (hcd : p-algebraMap ℂ (NCPolynomial k) w=c*d) :
    ∃ s t u : ℂ, s ≠ 0 ∧ c=s • a+algebraMap ℂ (NCPolynomial k) t ∧
      d=s⁻¹ • b+algebraMap ℂ (NCPolynomial k) u := by
  have habdeg := scalar_level_factor_degrees p a b z ha hb hab
  have hcddeg := scalar_level_factor_degrees p c d w hc hd hcd
  have ha1 : freeDegree a=1 := by have := (nonconstant_iff_freeDegree_pos a).mp ha; omega
  have hb1 : freeDegree b=1 := by have := (nonconstant_iff_freeDegree_pos b).mp hb; omega
  have hc1 : freeDegree c=1 := by have := (nonconstant_iff_freeDegree_pos c).mp hc; omega
  have hd1 : freeDegree d=1 := by have := (nonconstant_iff_freeDegree_pos d).mp hd; omega
  have htop (i j : Fin k) : freeCoefficients a [i]*freeCoefficients b [j] =
      freeCoefficients c [i]*freeCoefficients d [j] := by
    rw [← freeCoefficients_mul_top a b [i] [j] (by simpa using ha1.symm) (by simpa using hb1.symm),
      ← freeCoefficients_mul_top c d [i] [j] (by simpa using hc1.symm) (by simpa using hd1.symm),
      ← hab,← hcd]
    rw [freeCoefficients_sub_scalar_nonempty p z ([i]++[j]) (by simp),
      freeCoefficients_sub_scalar_nonempty p w ([i]++[j]) (by simp)]
  obtain ⟨s,hs,hca,hdb⟩ := rank_one_coefficients_proportional
    (fun i => freeCoefficients a [i]) (fun i => freeCoefficients b [i])
    (fun i => freeCoefficients c [i]) (fun i => freeCoefficients d [i])
    (exists_nonzero_linear_coefficient a ha ha1) (exists_nonzero_linear_coefficient b hb hb1) htop
  exact ⟨s,freeCoefficients c []-s*freeCoefficients a [],
    freeCoefficients d []-s⁻¹*freeCoefficients b [],hs,
    affine_eq_of_linear_coefficients a c ha1.le hc1.le s hca,
    affine_eq_of_linear_coefficients b d hb1.le hd1.le s⁻¹ hdb⟩

/-- Distinct levels and affine-equivalent factors force the original two
factors themselves to be affine-dependent. -/
theorem factors_affine_dependent_of_distinct_levels
    (p a b c d : NCPolynomial k) (z w s t u : ℂ)
    (hzw : z ≠ w) (ha : Nonconstant a) (hs : s ≠ 0)
    (hab : p-algebraMap ℂ (NCPolynomial k) z=a*b)
    (hcd : p-algebraMap ℂ (NCPolynomial k) w=c*d)
    (hc : c=s • a+algebraMap ℂ (NCPolynomial k) t)
    (hd : d=s⁻¹ • b+algebraMap ℂ (NCPolynomial k) u) :
    ∃ r v : ℂ, b=r • a+algebraMap ℂ (NCPolynomial k) v := by
  have ht : t ≠ 0 := by
    intro ht
    apply left_factors_distinct_levels_not_smul p a b c d z w hzw ha hab hcd s
    simpa [ht] using hc
  have hv : t*s⁻¹ ≠ 0 := mul_ne_zero ht (inv_ne_zero hs)
  have hp : p=a*b+z • (1:NCPolynomial k) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using sub_eq_iff_eq_add.mp hab
  have hexpand : p-w • (1:NCPolynomial k) =
      a*b+(s*u) • a+(t*s⁻¹) • b+(t*u) • (1:NCPolynomial k) := by
    rw [hc,hd] at hcd
    simpa only [Algebra.algebraMap_eq_smul_one,mul_add,add_mul,smul_mul_assoc,
      mul_smul_comm,smul_add,smul_smul,mul_inv_cancel₀ hs,inv_mul_cancel₀ hs,one_smul,
      mul_one,one_mul,mul_comm,add_assoc,add_comm,add_left_comm] using hcd
  have hlin : (t*s⁻¹) • b = -(s*u) • a+(z-w-t*u) • (1:NCPolynomial k) := by
    calc
      (t*s⁻¹) • b =
          (a*b+(s*u) • a+(t*s⁻¹) • b+(t*u) • (1:NCPolynomial k))-a*b-
            (s*u) • a-(t*u) • (1:NCPolynomial k) := by abel
      _ = (p-w • (1:NCPolynomial k))-a*b-(s*u) • a-(t*u) • (1:NCPolynomial k) := by rw [← hexpand]
      _ = _ := by rw [hp]; module
  refine ⟨-((t*s⁻¹)⁻¹*(s*u)),(t*s⁻¹)⁻¹*(z-w-t*u),?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  calc
    b = (t*s⁻¹)⁻¹ • ((t*s⁻¹) • b) := by simp only [smul_smul,inv_mul_cancel₀ hv,one_smul]
    _ = _ := by rw [hlin]; module

/-- Two different reducible levels of a quadratic polynomial force a genuine
univariate composition, contradicting noncompositeness. -/
theorem quadratic_noncomposite_factor_levels_eq (p a b c d : NCPolynomial k)
    (z w : ℂ) (hp : freeDegree p ≤ 2) (hncmp : Noncomposite p)
    (ha : Nonconstant a) (hb : Nonconstant b) (hc : Nonconstant c) (hd : Nonconstant d)
    (hab : p-algebraMap ℂ (NCPolynomial k) z=a*b)
    (hcd : p-algebraMap ℂ (NCPolynomial k) w=c*d) : z=w := by
  by_contra hzw
  obtain ⟨s,t,u,hs,hca,hdb⟩ := quadratic_level_factors_affine p a b c d z w hp ha hb hc hd hab hcd
  obtain ⟨r,v,hba⟩ := factors_affine_dependent_of_distinct_levels p a b c d z w s t u hzw ha hs hab hcd hca hdb
  have hdegrees := scalar_level_factor_degrees p a b z ha hb hab
  have hap := (nonconstant_iff_freeDegree_pos a).mp ha
  have hbp := (nonconstant_iff_freeDegree_pos b).mp hb
  have ha1 : freeDegree a=1 := by omega
  have hp2 : freeDegree p=2 := by omega
  have hnc : Nonconstant p := (nonconstant_iff_freeDegree_pos p).mpr (by omega)
  let F : Polynomial ℂ := Polynomial.C r*Polynomial.X^2+Polynomial.C v*Polynomial.X+Polynomial.C z
  have hF : p=Polynomial.aeval a F := by
    rw [sub_eq_iff_eq_add.mp hab,hba]
    simp only [F,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,mul_add,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,pow_two]
  obtain ⟨α,β,hα,hpaff⟩ := hncmp.affine_of_aeval hnc a F hF
  have hbound := freeDegree_smul_add_scalar_le a α β
  rw [← hpaff,hp2,ha1] at hbound
  omega

/-- Free Bertini is unconditional for noncomposite polynomials of degree at
most two: there is at most one reducible complex scalar level. -/
theorem quadratic_noncomposite_reducible_levels_subsingleton (p : NCPolynomial k)
    (hp : Nonconstant p) (hncmp : Noncomposite p) (hdeg : freeDegree p ≤ 2) :
    {z : ℂ | ¬ Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}.Subsingleton := by
  intro z hz w hw
  obtain ⟨a,b,hab,ha,hb,_⟩ := exists_nonconstant_factors_of_not_irreducible
    (p-algebraMap ℂ (NCPolynomial k) z) ((nonconstant_sub_scalar_iff p z).mpr hp) hz
  obtain ⟨c,d,hcd,hc,hd,_⟩ := exists_nonconstant_factors_of_not_irreducible
    (p-algebraMap ℂ (NCPolynomial k) w) ((nonconstant_sub_scalar_iff p w).mpr hp) hw
  exact quadratic_noncomposite_factor_levels_eq p a b c d z w hdeg hncmp ha hb hc hd hab hcd

theorem quadratic_noncomposite_reducible_levels_finite (p : NCPolynomial k)
    (hp : Nonconstant p) (hncmp : Noncomposite p) (hdeg : freeDegree p ≤ 2) :
    {z : ℂ | ¬ Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}.Finite :=
  (quadratic_noncomposite_reducible_levels_subsingleton p hp hncmp hdeg).finite

/-- Real energies inherit the same finite exceptional-set statement. -/
theorem quadratic_noncomposite_irreducible_real_levels (p : NCPolynomial k)
    (hp : Nonconstant p) (hncmp : Noncomposite p) (hdeg : freeDegree p ≤ 2) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ E ∉ T, Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ)) := by
  refine ⟨{E | ¬ Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ))},?_,?_⟩
  · have h := quadratic_noncomposite_reducible_levels_finite p hp hncmp hdeg
    exact h.preimage Complex.ofReal_injective.injOn
  · intro E hE
    exact not_not.mp hE

end PolynomialWigner
