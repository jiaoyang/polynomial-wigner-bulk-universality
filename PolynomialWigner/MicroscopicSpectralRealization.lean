import PolynomialWigner.MicroscopicTraceNormalization
import PolynomialWigner.SpectralReindexing

/-! The canonical spectral decomposition and any measurable realization of
the same characteristic polynomial give identical finite resolvent sums.
Multiplicity is retained throughout. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem eval_matrix_charpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Polynomial.eval z H.charpoly=Matrix.det (z•1-H) := by
  change (Polynomial.evalRingHom z) (Matrix.det H.charmatrix)=_
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i=j
  all_goals simp [Matrix.charmatrix,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,
    Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,hij]

theorem hermitian_charpoly_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) :
    H.charpoly=∏i,(Polynomial.X-Polynomial.C (hH.eigenvalues i:ℂ)) := by
  apply Polynomial.funext
  intro z
  rw [eval_matrix_charpoly]
  simpa only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using
    det_scalar_sub_of_unitary H hH.eigenvectorUnitary (fun i => (hH.eigenvalues i:ℂ))
      (unitary.coe_mul_star_self _) hH.spectral_theorem z

theorem eigenvalues_equiv_of_charpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (a : Fin N → ℝ)
    (ha : H.charpoly=∏i,(Polynomial.X-Polynomial.C (a i:ℂ))) :
    ∃e : Fin N ≃ Fin N,∀i,a (e i)=hH.eigenvalues i := by
  have hp := (hermitian_charpoly_eq H hH).symm.trans ha
  have hroots := congrArg Polynomial.roots hp
  have hl := Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset (Fin N)).val.map (fun i => (hH.eigenvalues i:ℂ)))
  have hr := Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset (Fin N)).val.map (fun i => (a i:ℂ)))
  simp only [Multiset.map_map,Function.comp_def,Finset.prod_map_val] at hl hr
  have hm := hl.symm.trans (hroots.trans hr)
  have hmreal := congrArg (Multiset.map Complex.re) hm
  simp only [Multiset.map_map,Function.comp_def,Complex.ofReal_re] at hmreal
  exact equiv_of_multiset_map_univ_eq _ _ hmreal

theorem sum_eigenvalues_of_charpoly {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (a : Fin N → ℝ)
    (ha : H.charpoly=∏i,(Polynomial.X-Polynomial.C (a i:ℂ)))
    {A : Type*} [AddCommMonoid A] (f : ℝ → A) :
    (∑i,f (hH.eigenvalues i))=∑i,f (a i) := by
  obtain ⟨e,he⟩ := eigenvalues_equiv_of_charpoly H hH a ha
  simp only [←he]
  exact e.sum_comp (fun i => f (a i))

namespace SpectralRealization
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (hp : SelfAdjointPolynomial p)

theorem microscopicResolvent_canonical (N : ℕ) (ω : Ω) (E σ center : ℝ) (w : ℂ) :
    microscopicResolvent
      (rescaledParticles (show (evalMatrix p (fun r => W.X N r ω)).IsHermitian from
        hp N _ (fun r => W.hermitian N r ω)).eigenvalues E σ) center w=
      microscopicResolvent (scaledParticles L E σ N ω) center w := by
  unfold microscopicResolvent
  congr 1
  exact sum_eigenvalues_of_charpoly _ _ _ (L.charpoly_eq N ω)
    (fun a => ((((N:ℝ)*σ*(a-E):ℝ):ℂ)-w)⁻¹)

theorem resolventDerivative_canonical (N : ℕ) (ω : Ω) (E σ : ℝ) (w : ℂ) :
    resolventDerivative
      (rescaledParticles (show (evalMatrix p (fun r => W.X N r ω)).IsHermitian from
        hp N _ (fun r => W.hermitian N r ω)).eigenvalues E σ) w=
      resolventDerivative (scaledParticles L E σ N ω) w := by
  exact sum_eigenvalues_of_charpoly _ _ _ (L.charpoly_eq N ω)
    (fun a => ((((N:ℝ)*σ*(a-E):ℝ):ℂ)-w)⁻¹^2)

theorem interaction_canonical (N : ℕ) (ω : Ω) (E σ : ℝ) (w v : ℂ) :
    interaction
      (rescaledParticles (show (evalMatrix p (fun r => W.X N r ω)).IsHermitian from
        hp N _ (fun r => W.hermitian N r ω)).eigenvalues E σ) w v=
      interaction (scaledParticles L E σ N ω) w v := by
  exact sum_eigenvalues_of_charpoly _ _ _ (L.charpoly_eq N ω)
    (fun a => ((((N:ℝ)*σ*(a-E):ℝ):ℂ)-w)⁻¹*((((N:ℝ)*σ*(a-E):ℝ):ℂ)-v)⁻¹^2)

include hp in
theorem microscopicTrace_matrixValue {d : ℕ} (P : Pencil k d) (hP : P.Realizes p)
    (N : ℕ) (ω : Ω) (E σ U : ℝ) (w : ℂ) (hN : N≠0) (hσ : σ≠0)
    (hz : (spectralParameter N E σ w).im≠0) :
    (SingleResolventTraceData.microscopic d N E σ U w hz).matrixValue P (fun r => W.X N r ω)=
      microscopicResolvent (scaledParticles L E σ N ω) (U/σ) w := by
  rw [SingleResolventTraceData.microscopic_matrixValue P p hp hP _
    (fun r => W.hermitian N r ω) E σ U w hN hσ hz]
  exact L.microscopicResolvent_canonical hp N ω E σ (U/σ) w

end SpectralRealization
end PolynomialWigner
