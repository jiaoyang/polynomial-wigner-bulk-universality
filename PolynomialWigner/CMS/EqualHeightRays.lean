import PolynomialWigner.LoopEquations

/-! The shifted equal-height rays used to select the numerator CMS signs. -/
noncomputable section
open scoped Topology BigOperators
open Filter
namespace PolynomialWigner.CMS

def equalHeightNumerators {q : ℕ} (ξ : Fin q → ℝ) (ε : Fin q → Sign) (R : ℝ) : Point q :=
  fun j => (ξ j:ℂ)-Complex.I*(realSign (ε j):ℂ)*(R:ℂ)

def equalHeightDenominators {q : ℕ} (ζ : Fin q → ℝ) (η : Fin q → Sign) (R : ℝ) : Point q :=
  fun j => (ζ j:ℂ)+Complex.I*(realSign (η j):ℂ)*(R:ℂ)

def equalHeightRay {q : ℕ} (ξ ζ : Fin q → ℝ) (ε η : Fin q → Sign) (R : ℝ) : Point (q+q) :=
  Fin.append (equalHeightNumerators ξ ε R) (equalHeightDenominators ζ η R)

@[simp] theorem equalHeightNumerators_re {q : ℕ} (ξ : Fin q → ℝ) (ε : Fin q → Sign) (R : ℝ) (j : Fin q) :
    (equalHeightNumerators ξ ε R j).re = ξ j := by cases ε j <;> simp [equalHeightNumerators,realSign]

@[simp] theorem equalHeightDenominators_re {q : ℕ} (ζ : Fin q → ℝ) (η : Fin q → Sign) (R : ℝ) (j : Fin q) :
    (equalHeightDenominators ζ η R j).re = ζ j := by cases η j <;> simp [equalHeightDenominators,realSign]

theorem equalHeightRay_collisionFree {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η : Fin q → Sign) (hξζ : Function.Injective (Fin.append ξ ζ)) (R : ℝ) :
    CollisionFree (equalHeightRay ξ ζ ε η R) := by
  have hre (j : Fin (q+q)) : (equalHeightRay ξ ζ ε η R j).re = Fin.append ξ ζ j := by
    refine Fin.addCases (fun i => ?_) (fun a => ?_) j
    · simp only [equalHeightRay,Fin.append_left,equalHeightNumerators_re]
    · simp only [equalHeightRay,Fin.append_right,equalHeightDenominators_re]
  intro i j hij
  apply hξζ
  simpa only [hre] using congrArg Complex.re hij

def equalHeightRate {q : ℕ} (ε τ : Fin q → Sign) : ℝ :=
  ∑ j, realSign (τ j)*realSign (ε j)

@[simp] theorem equalHeightRate_self {q : ℕ} (ε : Fin q → Sign) :
    equalHeightRate ε ε = q := by
  have h (j : Fin q) : realSign (ε j)*realSign (ε j) = 1 := by cases ε j <;> norm_num [realSign]
  simp [equalHeightRate,h]

theorem equalHeightRate_lt {q : ℕ} (ε τ : Fin q → Sign) (hne : τ ≠ ε) :
    equalHeightRate ε τ < q := by
  obtain ⟨j₀,hj₀⟩ : ∃ j,τ j ≠ ε j := Function.ne_iff.mp hne
  have hsum : (∑ j : Fin q,(1:ℝ)) = q := by simp
  rw [← hsum,equalHeightRate]
  apply Finset.sum_lt_sum
  · intro j _
    cases ε j <;> cases τ j <;> norm_num [realSign]
  · refine ⟨j₀,Finset.mem_univ _,?_⟩
    cases he : ε j₀ <;> cases ht : τ j₀ <;> simp [he,ht] at hj₀ ⊢ <;> norm_num [realSign]

theorem phase_equalHeightNumerators {q : ℕ} (ξ : Fin q → ℝ)
    (ε τ : Fin q → Sign) (R : ℝ) :
    phase τ (equalHeightNumerators ξ ε R) =
      phase τ (fun j => (ξ j:ℂ))+(R:ℂ)*(equalHeightRate ε τ:ℂ) := by
  unfold phase equalHeightNumerators equalHeightRate
  rw [Complex.ofReal_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul,ofReal_realSign,ofReal_realSign]
  cases he : ε j <;> cases ht : τ j <;>
    simp [signValue,he,ht,ofReal_realSign] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem phase_equalHeightDenominators {q : ℕ} (ζ : Fin q → ℝ)
    (η : Fin q → Sign) (R : ℝ) :
    phase η (equalHeightDenominators ζ η R) =
      phase η (fun j => (ζ j:ℂ))-(q:ℂ)*(R:ℂ) := by
  have he : equalHeightDenominators ζ η R = equalHeightNumerators ζ η (-R) := by
    funext j
    simp only [equalHeightDenominators,equalHeightNumerators,Complex.ofReal_neg]
    ring
  rw [he,phase_equalHeightNumerators,equalHeightRate_self,Complex.ofReal_natCast,Complex.ofReal_neg]
  ring

theorem phase_equalHeightRay {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η τ : Fin q → Sign) (R : ℝ) :
    phase (Fin.append τ η) (equalHeightRay ξ ζ ε η R) =
      phase τ (fun j => (ξ j:ℂ))+phase η (fun j => (ζ j:ℂ))+
        ((R*(equalHeightRate ε τ-q):ℝ):ℂ) := by
  rw [equalHeightRay,phase_append,phase_equalHeightNumerators,phase_equalHeightDenominators]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
  ring

end PolynomialWigner.CMS
