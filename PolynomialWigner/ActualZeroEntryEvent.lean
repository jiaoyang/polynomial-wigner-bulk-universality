import PolynomialWigner.ActualTestJetBounds
import PolynomialWigner.ZeroEntryEvent

/-! Actual fixed-support entry replacement and local resolvent good events. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil
variable {k d N : ℕ} (L : Pencil k d)

/-- The exact perturbation of the evaluated Hermitian pencil at an entry. -/
def hermitianEntryPerturbation (a : EntryIndex k N) (x : ℂ) :
    Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ :=
  x.re • L.actualHermitianDirections a false + x.im • L.actualHermitianDirections a true

theorem hermitianEntryPerturbation_supported (a : EntryIndex k N) (x : ℂ)
    (i j : Fin (d+1) × Fin N)
    (hout : i ∉ actualEntrySupport (d := d) a ∨ j ∉ actualEntrySupport (d := d) a) :
    L.hermitianEntryPerturbation a x i j = 0 := by
  simp only [hermitianEntryPerturbation,Matrix.add_apply,Matrix.smul_apply,
    L.actualHermitianDirections_supported a false i j hout,
    L.actualHermitianDirections_supported a true i j hout,smul_zero,add_zero]

theorem hermitianEntryPerturbation_mul_projection (a : EntryIndex k N) (x : ℂ) :
    L.hermitianEntryPerturbation a x * physicalProjection (actualEntrySupport (d := d) a) =
      L.hermitianEntryPerturbation a x := by
  ext i j
  rw [mul_physicalProjection_apply]
  by_cases h : j ∈ actualEntrySupport (d := d) a
  · simp [h]
  · simp [h,L.hermitianEntryPerturbation_supported a x i j (Or.inr h)]

theorem projection_mul_hermitianEntryPerturbation (a : EntryIndex k N) (x : ℂ) :
    physicalProjection (actualEntrySupport (d := d) a) * L.hermitianEntryPerturbation a x =
      L.hermitianEntryPerturbation a x := by
  ext i j
  rw [physicalProjection_mul_apply]
  by_cases h : i ∈ actualEntrySupport (d := d) a
  · simp [h]
  · simp [h,L.hermitianEntryPerturbation_supported a x i j (Or.inl h)]

/-- The true perturbation is bounded by a fixed coefficient times the entry
norm, including both dependent real coordinates of a complex entry. -/
theorem hermitianEntryPerturbation_entry_le (a : EntryIndex k N) (x : ℂ)
    (K : ℝ) (_hK : 0 ≤ K) (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K)
    (i j : Fin (d+1) × Fin N) : ‖L.hermitianEntryPerturbation a x i j‖ ≤ 4*K*‖x‖ := by
  have hu (b : Bool) : ‖L.actualHermitianDirections a b i j‖ ≤ 2*K :=
    (L.actualHermitianDirections_entry_le a b i j).trans
      (mul_le_mul_of_nonneg_left (hKentries a.1 i.1 j.1) (by norm_num))
  simp only [hermitianEntryPerturbation,Matrix.add_apply,Matrix.smul_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ ‖x‖*(2*K)+‖x‖*(2*K) := add_le_add
      (mul_le_mul (Complex.abs_re_le_norm x) (hu false) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (Complex.abs_im_le_norm x) (hu true) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- A good event at the zero-entry configuration controls all replacements
in a small entry disk, with a bound independent of derivative order and N. -/
theorem hermitian_replacement_disk_bound
    (p : NCPolynomial k) (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ) (M K T : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hT : 0 ≤ T) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K)
    (hG : ∀ i j, ‖((L.evaluate z
      (hermitianMatricesFromEntries (replaceEntry a 0 y₀)))⁻¹) i j‖ ≤ M)
    (hsmall : (((2*(d+1) : ℕ) : ℝ)^2) * M * (4*K*T) ≤ 1/2)
    (hcorrection : 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(4*K*T) ≤ 1)
    (x : ℂ) (hx : ‖x‖ ≤ T) :
    ∀ i j, ‖((L.evaluate z
      (hermitianMatricesFromEntries (replaceEntry a x y₀)))⁻¹) i j‖ ≤ 2*M := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let A := L.evaluate z (hermitianMatricesFromEntries (replaceEntry a 0 y₀))
  let H := L.evaluate z (hermitianMatricesFromEntries (replaceEntry a x y₀))
  have huA : IsUnit A := L.evaluate_hermitianReplaceEntry_isUnit p hL z hz a 0 y₀
  have huH : IsUnit H := L.evaluate_hermitianReplaceEntry_isUnit p hL z hz a x y₀
  have he : H = A - L.hermitianEntryPerturbation a x := by
    dsimp [H,A]
    rw [L.evaluate_hermitianReplaceEntry]
    simp only [hermitianEntryPerturbation,actualHermitianDirections,Bool.false_eq_true,↓reduceIte]
    abel
  have hcard : ((actualEntrySupport (d := d) a).card : ℝ) ≤ (2*(d+1) : ℕ) := by
    exact_mod_cast actualEntrySupport_card_le (d := d) a
  apply supported_inverse_entry_le_twice (actualEntrySupport (d := d) a) A A⁻¹
    (L.hermitianEntryPerturbation a x) H⁻¹ M (4*K*T) hM (by positivity)
  · rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.inverse_mul_cancel A huA
  · rw [← he,Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.mul_inverse_cancel H huH
  · exact L.hermitianEntryPerturbation_mul_projection a x
  · exact L.projection_mul_hermitianEntryPerturbation a x
  · exact hG
  · intro i j
    exact (L.hermitianEntryPerturbation_entry_le a x K hK hKentries i j).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  · apply le_trans _ hsmall
    gcongr
  · apply le_trans _ hcorrection
    gcongr

end Pencil
/-- The zero-entry resolvent event inherits the original ensemble probability
bound, with only the actual Wigner entry tail as an additional cost. -/
theorem WignerInput.actual_zero_entry_bad_probability
    {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (W : WignerInput k β Ω μ) (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (hN : 0 < N) (z : ℂ) (hz : z.im ≠ 0) (a : EntryIndex k N)
    (M K T : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hT : 0 < T)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hsmall : (((2*(d+1) : ℕ) : ℝ)^2)*M*(4*K*((Real.sqrt N)⁻¹*T)) ≤ 1/2)
    (hcorrection : 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(4*K*((Real.sqrt N)⁻¹*T)) ≤ 1)
    (j : ℕ) :
    μ {ω | ¬∀ i j, ‖((P.evaluate z (hermitianMatricesFromEntries
      (replaceEntry a 0 (fun b : OtherEntry a => W.entryTuple N ω b))))⁻¹) i j‖ ≤ 2*M} ≤
      μ {ω | ¬∀ i j, ‖((P.evaluate z (fun r => W.X N r ω))⁻¹) i j‖ ≤ M} +
        ENNReal.ofReal (W.entryMomentConstant j/T^j) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let A := fun ω => P.evaluate z (hermitianMatricesFromEntries (W.entryTuple N ω))
  let A₀ := fun ω => P.evaluate z (hermitianMatricesFromEntries
    (replaceEntry a 0 (fun b : OtherEntry a => W.entryTuple N ω b)))
  let V := fun ω => -P.hermitianEntryPerturbation a (W.entryTuple N ω a)
  have he (ω : Ω) : A ω - V ω = A₀ ω := by
    have hh := P.evaluate_hermitianReplaceEntry z a (W.entryTuple N ω a)
      (fun b : OtherEntry a => W.entryTuple N ω b)
    have hr : replaceEntry a (W.entryTuple N ω a) (fun b : OtherEntry a => W.entryTuple N ω b) =
        W.entryTuple N ω := replaceEntry_original (fun b ω => W.entryTuple N ω b) a ω
    rw [hr] at hh
    dsimp [A,A₀,V]
    rw [hh]
    simp only [Pencil.hermitianEntryPerturbation,Pencil.actualHermitianDirections,
      Bool.false_eq_true,↓reduceIte]
    abel
  have hu (ω : Ω) : IsUnit (A ω) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    exact (hP N _ z (hermitianMatricesFromEntries_hermitian _) hz).1
  have hu₀ (ω : Ω) : IsUnit (A₀ ω) :=
    P.evaluate_hermitianReplaceEntry_isUnit p hP z hz a 0 _
  have hcard : ((actualEntrySupport (d := d) a).card : ℝ) ≤ (2*(d+1) : ℕ) := by
    exact_mod_cast actualEntrySupport_card_le (d := d) a
  have hVP (ω : Ω) : V ω * physicalProjection (actualEntrySupport (d := d) a) = V ω := by
    dsimp [V]
    rw [neg_mul,P.hermitianEntryPerturbation_mul_projection]
  have hPV (ω : Ω) : physicalProjection (actualEntrySupport (d := d) a) * V ω = V ω := by
    dsimp [V]
    rw [mul_neg,P.projection_mul_hermitianEntryPerturbation]
  have hb := W.zero_entry_bad_probability N hN a.1 a.2.1.1 a.2.1.2
    (actualEntrySupport (d := d) a) A (fun ω => (A ω)⁻¹) V (fun ω => (A₀ ω)⁻¹)
    M (4*K) T hM (by positivity) hT
    (fun ω => by dsimp only; rw [Matrix.nonsing_inv_eq_ringInverse]; exact Ring.inverse_mul_cancel _ (hu ω))
    (fun ω => by dsimp only; rw [he ω,Matrix.nonsing_inv_eq_ringInverse]; exact Ring.mul_inverse_cancel _ (hu₀ ω))
    hVP hPV
    (fun ω i j => by simpa only [V,Matrix.neg_apply,norm_neg] using
      P.hermitianEntryPerturbation_entry_le a (W.entryTuple N ω a) K hK hKentries i j)
    (by apply le_trans _ hsmall; gcongr)
    (by apply le_trans _ hcorrection; gcongr) j
  simpa only [A,A₀,W.hermitianMatricesFromEntries_entryTuple] using hb

end PolynomialWigner
