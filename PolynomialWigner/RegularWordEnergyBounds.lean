import PolynomialWigner.AdjointTraceFamily

/-! Direct HS inputs for the genuine projected source and second-cumulant channels. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace RegularWordCutBounds
variable {k d N : ℕ} {P : Pencil k d} {T : TwoResolventTraceData d}
variable {z : EntryIndex k N → ℂ} {M η Z Q₂ E₂ Q₃ E₃ : ℝ}
variable (h : RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃)
include h

theorem pair_hs_scale (hη : 0<η) (hZ : 0≤Z) (hE₂ : 0≤E₂) :
    Real.sqrt (physicalBlockEnergy (P.physicalTwoResolvent T.zs T.zt
      (hermitianMatricesFromEntries z) T.Ba))≤Real.sqrt E₂*Real.sqrt N/η*Real.sqrt Z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [mul_pow,div_pow,Real.sq_sqrt hE₂,Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt hZ]
  exact h.pair_energy.trans_eq (by ring)

theorem first_trace_hs_scale (hη : 0<η) (hZ : 0≤Z) (hE₃ : 0≤E₃) :
    Real.sqrt (physicalBlockEnergy (T.firstTraceCut P (hermitianMatricesFromEntries z)))≤
      (2*Real.sqrt E₃)*Real.sqrt N/η^2*Real.sqrt Z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [mul_pow,div_pow,Real.sq_sqrt hE₃,Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt hZ]
  exact h.first_energy.trans_eq (by ring)

end RegularWordCutBounds
end PolynomialWigner
