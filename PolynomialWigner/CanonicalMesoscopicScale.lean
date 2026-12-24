import PolynomialWigner.CanonicalMomentEvent
import PolynomialWigner.MinimalDeterministicAssembly

/-! Mesoscopic heights supply the global growth and weak-scale inputs. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The strong mesoscopic height range implies the weaker scale used in
the differentiated cut allocation, and bounds the rough inverse height. -/
theorem mesoscopic_weak_scale_and_inverse {N : ℕ} {η : ℝ} (hN : 0<N)
    (hη : (N:ℝ)^(-(2/3:ℝ))≤η) :
    1≤(Real.sqrt N)^3*η^2 ∧ η⁻¹≤(N:ℝ) := by
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hηp : 0<η := (Real.rpow_pos_of_pos hNr _).trans_le hη
  have h₂ := one_le_rpow_mul_rpow_of_lower_bound hNr hη (show (0:ℝ)≤2 by norm_num)
  have h₁ := one_le_rpow_mul_rpow_of_lower_bound hNr hη (show (0:ℝ)≤1 by norm_num)
  norm_num [Real.rpow_natCast] at h₂ h₁
  have hs : (Real.sqrt (N:ℝ))^3=(N:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hNr.le]
    norm_num
  constructor
  · rw [hs]
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (sq_nonneg _))
  · have hden : 1≤(N:ℝ)*η := h₁.trans
      (mul_le_mul_of_nonneg_right (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hN1 (show (2/3:ℝ)≤1 by norm_num)) hηp.le)
    simpa only [one_div] using (div_le_iff₀ hηp).mpr hden

/-- The actual minimal pencil's polynomial inverse growth supplies a
single pair of rough constants for both spectral signs. -/
theorem MinimalDeterministicData.mesoscopic_inverse_growth {k d : ℕ}
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : MinimalDeterministicData p hp P D) (E : ℝ) (η : ℕ → ℝ)
    (hη : ∀ N,0<η N) (hlo : ∀ N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) :
    ∃ C : ℝ,0≤C ∧ ∃ r : ℕ,∀ N,0<N → ∀ z : EntryIndex k N → ℂ,∀ s : Bool,∀ u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        C*((N:ℝ)*entryNormEnvelope z)^r := by
  have hsign (s : Bool) := A.uniform_inverse_growth (fun N=>schurSignedParameter E (η N) s)
    (fun N=>schurSignedParameter_im_ne E (η N) (hη N) s) 1 (by norm_num) 1
  have hgrowth (s : Bool) : UniformEntryBound k (fun N=>Fin (d+1)×Fin N) (fun N=>Fin (d+1)×Fin N)
      (fun N z=>(P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) := by
    apply hsign s
    intro N hN
    have hi := abs_im_signedSpectralPoint E (η N) (hη N).le (!s)
    rw [←schurSignedParameter_eq_signedSpectralPoint] at hi
    simpa only [hi,pow_one,one_mul] using (mesoscopic_weak_scale_and_inverse hN (hlo N hN)).2
  obtain ⟨C,hC,r,hr⟩ := uniformEntryBound_finite_family
    (fun (s:Bool) N (z : EntryIndex k N → ℂ)=>
      (P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) hgrowth
  exact ⟨C,hC,r,fun N hN z s u w=>hr s N hN z u w⟩

end PolynomialWigner
