import PolynomialWigner.CutEnergyScales

/-! Explicit ordinary-word inputs for the actual cumulant cuts. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- These assumptions concern only ordinary resolvent words before entry
differentiation. They are the precise pair/triple bounds consumed by (3.43)--(3.44). -/
structure RegularWordCutBounds {k d N : ℕ} (P : Pencil k d) (T : TwoResolventTraceData d)
    (z : EntryIndex k N → ℂ) (M η Z Q₂ E₂ Q₃ E₃ : ℝ) : Prop where
  single : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then T.zt else T.zs)
    (hermitianMatricesFromEntries z) i j‖ ≤ M
  pair_max : ∀ i j, ‖P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba i j‖ ≤ Q₂/η
  pair_energy : physicalBlockEnergy (P.physicalTwoResolvent T.zs T.zt
    (hermitianMatricesFromEntries z) T.Ba) ≤ E₂*(N : ℝ)*Z/η^2
  cyclic_pair_max : ∀ b c i j, ‖T.cutPair P (hermitianMatricesFromEntries z) b c i j‖ ≤ Q₂/η
  cyclic_pair_energy : ∀ b c, physicalBlockEnergy (T.cutPair P
    (hermitianMatricesFromEntries z) b c) ≤ E₂*(N : ℝ)*Z/η^2
  cyclic_triple_max : ∀ b i j, ‖T.cutTriple P (hermitianMatricesFromEntries z) b i j‖ ≤ Q₃/η^2
  cyclic_triple_energy : ∀ b, physicalBlockEnergy (T.cutTriple P
    (hermitianMatricesFromEntries z) b) ≤ E₃*(N : ℝ)*Z/η^4

namespace RegularWordCutBounds
variable {k d N : ℕ} {P : Pencil k d} {T : TwoResolventTraceData d}
variable {z : EntryIndex k N → ℂ} {M η Z Q₂ E₂ Q₃ E₃ : ℝ}
variable (h : RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃)
include h

theorem first_energy : physicalBlockEnergy (T.firstTraceCut P (hermitianMatricesFromEntries z)) ≤
    (4*E₃)*(N : ℝ)*Z/(η^2)^2 := by
  apply (T.firstTraceCut_energy_scale P _ _ h.cyclic_triple_energy).trans_eq
  rw [←pow_mul]
  norm_num
  ring

/-- The higher trace cut contains one triple, or a product of two pairs.
Its combined energy still has the same fourth inverse-eta power. -/
theorem higher_energy (hη : 0 < η) :
    physicalBlockEnergy (T.cutTriple P (hermitianMatricesFromEntries z) false)+
      physicalBlockEnergy (T.cutTriple P (hermitianMatricesFromEntries z) true)+
      16*(Q₂/η)^2*(physicalBlockEnergy (T.cutPair P (hermitianMatricesFromEntries z) false true)+
        physicalBlockEnergy (T.cutPair P (hermitianMatricesFromEntries z) true true)) ≤
      (2*E₃+32*Q₂^2*E₂)*(N : ℝ)*Z/(η^2)^2 := by
  apply (add_le_add (add_le_add (h.cyclic_triple_energy false) (h.cyclic_triple_energy true))
    (mul_le_mul_of_nonneg_left (add_le_add (h.cyclic_pair_energy false true) (h.cyclic_pair_energy true true))
      (by positivity))).trans_eq
  field_simp
  ring

end RegularWordCutBounds
end PolynomialWigner
