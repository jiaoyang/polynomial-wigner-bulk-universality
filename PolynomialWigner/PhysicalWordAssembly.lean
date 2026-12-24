import PolynomialWigner.RegularWordCutInput

/-! Assemble the actual cyclic cut words from bounds for ordinary words. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace TwoResolventTraceData
variable {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)

theorem cutSpectral_mem (v : Bool) (i : Fin 3) : T.cutSpectral v i=T.zs ∨ T.cutSpectral v i=T.zt := by
  unfold cutSpectral
  split <;> cases v <;> simp

theorem cutLeft_mem (v : Bool) : T.cutLeft v=T.Ba ∨ T.cutLeft v=T.Bb := by
  cases v <;> simp [cutLeft]

theorem cutRight_mem (v : Bool) : T.cutRight v=T.Ba ∨ T.cutRight v=T.Bb := by
  cases v <;> simp [cutRight]

/-- All words consumed by the differentiated cuts are the same ordinary
pair and triple words, with only their cyclic order changed. -/
theorem regularWordCutBounds_of_words (z : EntryIndex k N → ℂ) (M η Z Q₂ E₂ Q₃ E₃ : ℝ)
    (hsingle : ∀ (s : Bool) i j,‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖≤M)
    (hpmax : ∀ zs zt, (zs=T.zs ∨ zs=T.zt) → (zt=T.zs ∨ zt=T.zt) →
      ∀ B:InternalMatrix d, (B=T.Ba ∨ B=T.Bb) → ∀ i j : Fin N,
      ‖(P.physicalResolvent zs (hermitianMatricesFromEntries z)*physicalLift (n:=Fin N) B*
        P.physicalResolvent zt (hermitianMatricesFromEntries z)) i j‖≤Q₂/η)
    (hpenergy : ∀ zs zt, (zs=T.zs ∨ zs=T.zt) → (zt=T.zs ∨ zt=T.zt) →
      ∀ B:InternalMatrix d, (B=T.Ba ∨ B=T.Bb) →
      physicalBlockEnergy (P.physicalResolvent zs (hermitianMatricesFromEntries z)*physicalLift (n:=Fin N) B*
        P.physicalResolvent zt (hermitianMatricesFromEntries z))≤E₂*(N:ℝ)*Z/η^2)
    (htmax : ∀ zs zt zu, (zs=T.zs ∨ zs=T.zt) → (zt=T.zs ∨ zt=T.zt) → (zu=T.zs ∨ zu=T.zt) →
      ∀ B C:InternalMatrix d, (B=T.Ba ∨ B=T.Bb) → (C=T.Ba ∨ C=T.Bb) → ∀ i j : Fin N,
      ‖(P.physicalResolvent zs (hermitianMatricesFromEntries z)*physicalLift (n:=Fin N) B*
        P.physicalResolvent zt (hermitianMatricesFromEntries z)*physicalLift (n:=Fin N) C*
        P.physicalResolvent zu (hermitianMatricesFromEntries z)) i j‖≤Q₃/η^2)
    (htenergy : ∀ zs zt zu, (zs=T.zs ∨ zs=T.zt) → (zt=T.zs ∨ zt=T.zt) → (zu=T.zs ∨ zu=T.zt) →
      ∀ B C:InternalMatrix d, (B=T.Ba ∨ B=T.Bb) → (C=T.Ba ∨ C=T.Bb) →
      physicalBlockEnergy (P.physicalResolvent zs (hermitianMatricesFromEntries z)*physicalLift (n:=Fin N) B*
        P.physicalResolvent zt (hermitianMatricesFromEntries z)*physicalLift (n:=Fin N) C*
        P.physicalResolvent zu (hermitianMatricesFromEntries z))≤E₃*(N:ℝ)*Z/η^4) :
    RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃ := by
  constructor
  · exact hsingle
  · exact hpmax T.zs T.zt (Or.inl rfl) (Or.inr rfl) T.Ba (Or.inl rfl)
  · exact hpenergy T.zs T.zt (Or.inl rfl) (Or.inr rfl) T.Ba (Or.inl rfl)
  · intro b c i j
    unfold cutPair
    split
    · exact hpmax _ _ (T.cutSpectral_mem b 1) (T.cutSpectral_mem b 2) _ (T.cutRight_mem b) i j
    · exact hpmax _ _ (T.cutSpectral_mem b 0) (T.cutSpectral_mem b 1) _ (T.cutLeft_mem b) i j
  · intro b c
    unfold cutPair
    split
    · exact hpenergy _ _ (T.cutSpectral_mem b 1) (T.cutSpectral_mem b 2) _ (T.cutRight_mem b)
    · exact hpenergy _ _ (T.cutSpectral_mem b 0) (T.cutSpectral_mem b 1) _ (T.cutLeft_mem b)
  · intro b i j
    exact htmax _ _ _ (T.cutSpectral_mem b 0) (T.cutSpectral_mem b 1) (T.cutSpectral_mem b 2)
      _ _ (T.cutLeft_mem b) (T.cutRight_mem b) i j
  · intro b
    exact htenergy _ _ _ (T.cutSpectral_mem b 0) (T.cutSpectral_mem b 1) (T.cutSpectral_mem b 2)
      _ _ (T.cutLeft_mem b) (T.cutRight_mem b)

end TwoResolventTraceData
end PolynomialWigner
