import PolynomialWigner.GaussianLinearPencil

/-! Global boundedness of the actual Gaussian scalar-loop test derivatives. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- For the linear pencil the rough envelope is the constant one. -/
theorem gaussianLinearPencil_constant_envelope {N : ℕ} (ζ : ℂ) (hζ : ζ.im≠0) :
    NormPolynomialBound (fun _ : EntryIndex 1 N → ℂ=>(1:ℝ))
      (fun z=>(gaussianLinearPencil.evaluate ζ (hermitianMatricesFromEntries z))⁻¹) := by
  apply NormPolynomialBound.matrix_of_entries _ (fun _=>le_rfl)
  intro i j
  refine ⟨(N:ℝ)*|ζ.im|⁻¹,by positivity,0,fun z=>?_⟩
  simpa only [pow_zero,mul_one] using gaussianLinearPencil_entry_bound (hermitianMatricesFromEntries z)
    (hermitianMatricesFromEntries_hermitian z) ζ hζ i j

/-- Every actual mixed derivative of the coefficient times trace product is
bounded on all entry configurations, with no cutoff or local-law event. -/
theorem gaussianLinearPencil_singleEntryProductDerivative_bounded {N : ℕ}
    (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData 0))
    (v : EntryIndex 1 N × Bool) (q : ℕ×ℕ) :
    ∃C : ℝ,0≤C ∧ ∀z : EntryIndex 1 N → ℂ,
      ‖singleEntryProductDerivative gaussianLinearPencil gaussianLinearPolynomial
        gaussianLinearPencil_realizes ζ hζ l v q z‖≤C := by
  obtain ⟨C,hC,m,hb⟩ := polynomialBound_singleEntryProductDerivative gaussianLinearPencil
    gaussianLinearPolynomial gaussianLinearPencil_realizes ζ hζ l (fun _=>1) (fun _=>le_rfl)
    (gaussianLinearPencil_constant_envelope ζ hζ)
    (fun S _=>gaussianLinearPencil_constant_envelope S.z S.hz) v q
  exact ⟨C,hC,fun z=>by simpa using hb z⟩

theorem gaussianLinearPencil_singleTraceProduct_bounded {N : ℕ}
    (l : List (SingleResolventTraceData 0)) (a : EntryIndex 1 N) (q : ℕ×ℕ) :
    ∃C : ℝ,0≤C ∧ ∀z : EntryIndex 1 N → ℂ,
      ‖(singleTraceProductJet gaussianLinearPencil gaussianLinearPolynomial gaussianLinearPencil_realizes
        l a (fun j=>z j)).value q (z a).re (z a).im‖≤C := by
  obtain ⟨C,hC,m,hb⟩ := polynomialBound_singleTraceProductJet gaussianLinearPencil
    gaussianLinearPolynomial gaussianLinearPencil_realizes l (fun _=>1) (fun _=>le_rfl)
    (fun S _=>gaussianLinearPencil_constant_envelope S.z S.hz) a q
  exact ⟨C,hC,fun z=>by simpa using hb z⟩

end PolynomialWigner
