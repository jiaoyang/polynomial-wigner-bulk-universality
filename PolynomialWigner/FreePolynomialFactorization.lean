import PolynomialWigner.PolynomialFM
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Elementary free-polynomial factorization foundations. The degree formula
is proved directly from word coefficients: a top-degree concatenation has a
unique possible cut. In particular the units are exactly nonzero scalars.
These results do not assume free Bertini, a centralizer theorem, or free-locus
irreducibility. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ}

theorem freeCoefficients_mul (p q : NCPolynomial k) (w : List (Fin k)) :
    freeCoefficients (p*q) w = ∑ u ∈ (freeCoefficients p).support,
      ∑ v ∈ (freeCoefficients q).support,
        if u ++ v = w then freeCoefficients p u * freeCoefficients q v else 0 := by
  classical
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p*q)) w = _
  rw [map_mul, MonoidAlgebra.mul_apply]
  simp only [Finsupp.sum, freeCoefficients]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  congr 1

theorem length_le_freeDegree_of_mem_support (p : NCPolynomial k) (w : List (Fin k))
    (hw : w ∈ (freeCoefficients p).support) : w.length ≤ freeDegree p := Finset.le_sup hw

/-- No cancellation can lower the concatenated top-degree coefficient: the
only possible split has the prescribed two top lengths. -/
theorem freeCoefficients_mul_top (p q : NCPolynomial k) (u v : List (Fin k))
    (hu : u.length = freeDegree p) (hv : v.length = freeDegree q) :
    freeCoefficients (p*q) (u++v) = freeCoefficients p u * freeCoefficients q v := by
  classical
  rw [freeCoefficients_mul]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b hb hne
      simp only [List.append_right_inj]
      exact if_neg hne
    · intro hv'
      simp [Finsupp.not_mem_support_iff.mp hv']
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro he
    have haL := length_le_freeDegree_of_mem_support p a ha
    have hbL := length_le_freeDegree_of_mem_support q b hb
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    have hl : a.length = u.length := by omega
    exact hne (List.append_inj_left he hl)
  · intro hu'
    simp [Finsupp.not_mem_support_iff.mp hu']

theorem freeDegree_mul_le (p q : NCPolynomial k) : freeDegree (p*q) ≤ freeDegree p + freeDegree q := by
  classical
  apply Finset.sup_le
  intro w hw
  by_contra hlt
  have hz : freeCoefficients (p*q) w = 0 := by
    rw [freeCoefficients_mul]
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    apply if_neg
    intro he
    have huL := length_le_freeDegree_of_mem_support p u hu
    have hvL := length_le_freeDegree_of_mem_support q v hv
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    omega
  exact (Finsupp.mem_support_iff.mp hw) hz

theorem exists_top_word (p : NCPolynomial k) (hp : p ≠ 0) :
    ∃ w : List (Fin k), freeCoefficients p w ≠ 0 ∧ w.length = freeDegree p := by
  have hf : freeCoefficients p ≠ 0 := by
    intro he
    apply hp
    exact (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).injective
      (he.trans (map_zero _).symm)
  have hs : (freeCoefficients p).support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  obtain ⟨w,hw,he⟩ := (freeCoefficients p).support.exists_mem_eq_sup hs List.length
  exact ⟨w,Finsupp.mem_support_iff.mp hw,he.symm⟩

/-- Exact degree additivity in the actual noncommutative polynomial algebra. -/
theorem freeDegree_mul (p q : NCPolynomial k) (hp : p ≠ 0) (hq : q ≠ 0) :
    freeDegree (p*q) = freeDegree p + freeDegree q := by
  apply le_antisymm (freeDegree_mul_le p q)
  obtain ⟨u,hu,huL⟩ := exists_top_word p hp
  obtain ⟨v,hv,hvL⟩ := exists_top_word q hq
  have hh : freeCoefficients (p*q) (u++v) ≠ 0 := by
    rw [freeCoefficients_mul_top p q u v huL hvL]
    exact mul_ne_zero hu hv
  simpa only [List.length_append, huL, hvL] using
    length_le_freeDegree_of_mem_support (p*q) (u++v) (Finsupp.mem_support_iff.mpr hh)

@[simp] theorem freeDegree_scalar (c : ℂ) : freeDegree (algebraMap ℂ (NCPolynomial k) c) = 0 := by
  classical
  unfold freeDegree
  rw [freeCoefficients_algebraMap]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro w hw
  have hh : w = [] := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  simp [hh]

@[simp] theorem freeDegree_zero : freeDegree (0 : NCPolynomial k) = 0 := by
  simpa using freeDegree_scalar (k := k) 0

@[simp] theorem freeDegree_one : freeDegree (1 : NCPolynomial k) = 0 := by
  simpa using freeDegree_scalar (k := k) 1

theorem freeDegree_eq_zero_iff (p : NCPolynomial k) :
    freeDegree p = 0 ↔ ∃ c : ℂ, p = algebraMap ℂ (NCPolynomial k) c := by
  constructor
  · intro hp
    refine ⟨freeCoefficients p [], ?_⟩
    apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
    change freeCoefficients p = freeCoefficients _
    rw [freeCoefficients_algebraMap]
    ext w
    cases w with
    | nil => simp
    | cons r w =>
      rw [freeCoefficients_eq_zero_of_degree_lt p (r::w) (by simp [hp])]
      simp
  · rintro ⟨c,rfl⟩
    exact freeDegree_scalar c

theorem nonconstant_iff_freeDegree_pos (p : NCPolynomial k) : Nonconstant p ↔ 0 < freeDegree p := by
  constructor
  · intro hp
    by_contra hh
    obtain ⟨c,hc⟩ := (freeDegree_eq_zero_iff p).mp (by omega)
    exact hp c hc
  · intro hp c hc
    rw [hc, freeDegree_scalar] at hp
    omega

theorem freeDegree_pow (p : NCPolynomial k) (hp : p ≠ 0) (n : ℕ) :
    freeDegree (p^n) = n * freeDegree p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, freeDegree_mul _ _ (pow_ne_zero _ hp) hp, ih]; ring

/-- Units of the free polynomial algebra are exactly the nonzero scalar
polynomials. This identifies its ring-theoretic factorization notion. -/
theorem isUnit_freePolynomial_iff (p : NCPolynomial k) :
    IsUnit p ↔ ∃ c : ℂ, c ≠ 0 ∧ p = algebraMap ℂ (NCPolynomial k) c := by
  constructor
  · intro hp
    obtain ⟨u,rfl⟩ := hp
    have he := freeDegree_mul (u : NCPolynomial k) (↑u⁻¹) u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, freeDegree_one] at he
    obtain ⟨c,hc⟩ := (freeDegree_eq_zero_iff (u : NCPolynomial k)).mp (by omega)
    refine ⟨c,?_,hc⟩
    intro hzero
    exact u.ne_zero (by simpa [hzero] using hc)
  · rintro ⟨c,hc,rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (NCPolynomial k))

theorem Nonconstant.not_isUnit {p : NCPolynomial k} (hp : Nonconstant p) : ¬ IsUnit p := by
  rintro h
  obtain ⟨c,_,he⟩ := (isUnit_freePolynomial_iff p).mp h
  exact hp c he

theorem Nonconstant.ne_zero {p : NCPolynomial k} (hp : Nonconstant p) : p ≠ 0 := by
  intro hz
  exact hp 0 (by simpa using hz)

theorem nonconstant_or_isUnit (p : NCPolynomial k) (hp : p ≠ 0) : Nonconstant p ∨ IsUnit p := by
  classical
  by_cases h : Nonconstant p
  · exact Or.inl h
  · right
    simp only [Nonconstant, not_forall, not_not] at h
    obtain ⟨c,hc⟩ := h
    apply (isUnit_freePolynomial_iff p).mpr
    refine ⟨c,?_,hc⟩
    intro hz
    exact hp (by simpa [hz] using hc)

theorem irreducible_nonconstant {p : NCPolynomial k} (hp : Irreducible p) : Nonconstant p := by
  rcases nonconstant_or_isUnit p hp.ne_zero with h | h
  · exact h
  · exact False.elim (hp.not_isUnit h)

/-- Ring irreducibility is exactly absence of a factorization into two
nonconstant free polynomials; scalar factors are precisely the units. -/
theorem irreducible_freePolynomial_iff (p : NCPolynomial k) :
    Irreducible p ↔ Nonconstant p ∧
      ∀ a b : NCPolynomial k, p = a*b → ¬ (Nonconstant a ∧ Nonconstant b) := by
  constructor
  · intro hp
    refine ⟨irreducible_nonconstant hp, ?_⟩
    intro a b he hab
    rcases hp.isUnit_or_isUnit he with ha | hb
    · exact hab.1.not_isUnit ha
    · exact hab.2.not_isUnit hb
  · rintro ⟨hp,hf⟩
    apply irreducible_iff.mpr
    refine ⟨hp.not_isUnit, ?_⟩
    intro a b he
    have ha : a ≠ 0 := by intro hz; apply hp.ne_zero; simp [he,hz]
    have hb : b ≠ 0 := by intro hz; apply hp.ne_zero; simp [he,hz]
    rcases nonconstant_or_isUnit a ha with ha' | ha'
    · rcases nonconstant_or_isUnit b hb with hb' | hb'
      · exact False.elim (hf a b he ⟨ha',hb'⟩)
      · exact Or.inr hb'
    · exact Or.inl ha'

/-- Reducible nonconstant polynomials have genuine positive-degree factors,
and both factor degrees are bounded by the original degree. -/
theorem exists_nonconstant_factors_of_not_irreducible (p : NCPolynomial k)
    (hp : Nonconstant p) (hi : ¬ Irreducible p) :
    ∃ a b : NCPolynomial k, p = a*b ∧ Nonconstant a ∧ Nonconstant b ∧
      freeDegree a < freeDegree p ∧ freeDegree b < freeDegree p := by
  classical
  have hh := mt (irreducible_freePolynomial_iff p).mpr hi
  simp only [not_and, not_forall, not_not] at hh
  obtain ⟨a,b,he,ha,hb⟩ := hh hp
  have hdeg : freeDegree p = freeDegree a + freeDegree b := by
    rw [he,freeDegree_mul a b ha.ne_zero hb.ne_zero]
  have ha' := (nonconstant_iff_freeDegree_pos a).mp ha
  have hb' := (nonconstant_iff_freeDegree_pos b).mp hb
  exact ⟨a,b,he,ha,hb,by omega,by omega⟩

theorem nonconstant_sub_scalar_iff (p : NCPolynomial k) (z : ℂ) :
    Nonconstant (p - algebraMap ℂ (NCPolynomial k) z) ↔ Nonconstant p := by
  constructor
  · intro hp c hc
    exact hp (c-z) (by rw [hc,map_sub])
  · intro hp c hc
    apply hp (c+z)
    rw [map_add]
    exact sub_eq_iff_eq_add.mp hc

/-- Scalar level shifts preserve precisely the original noncompositeness
condition. This normalizes the polynomial before reciprocal factorization. -/
theorem noncomposite_sub_scalar_iff (p : NCPolynomial k) (z : ℂ) :
    Noncomposite (p - algebraMap ℂ (NCPolynomial k) z) ↔ Noncomposite p := by
  constructor
  · intro hp h
    obtain ⟨q,F,hF,he⟩ := h
    apply hp
    refine ⟨q,F-Polynomial.C z,by simpa using hF,?_⟩
    rw [map_sub,Polynomial.aeval_C,he]
  · intro hp h
    obtain ⟨q,F,hF,he⟩ := h
    apply hp
    refine ⟨q,F+Polynomial.C z,by simpa using hF,?_⟩
    rw [map_add,Polynomial.aeval_C,← he,sub_add_cancel]

/-- A noncomposite nonconstant polynomial can be a polynomial in another
free polynomial only by an affine change with nonzero slope. This is the
precise elementary bridge used after a centralizer generator is obtained. -/
theorem Noncomposite.affine_of_aeval {p : NCPolynomial k}
    (hp : Noncomposite p) (hnc : Nonconstant p) (q : NCPolynomial k)
    (F : Polynomial ℂ) (hF : p = Polynomial.aeval q F) :
    ∃ a b : ℂ, a ≠ 0 ∧ p = a • q + algebraMap ℂ (NCPolynomial k) b := by
  have hd : F.natDegree ≤ 1 := by
    by_contra hh
    exact hp ⟨q,F,by omega,hF⟩
  have he : p = F.coeff 1 • q + algebraMap ℂ (NCPolynomial k) (F.coeff 0) := by
    rw [hF,Polynomial.eq_X_add_C_of_natDegree_le_one hd]
    simp [Algebra.smul_def]
  refine ⟨F.coeff 1,F.coeff 0,?_,he⟩
  intro hz
  exact hnc (F.coeff 0) (by simpa [hz] using he)

end PolynomialWigner
