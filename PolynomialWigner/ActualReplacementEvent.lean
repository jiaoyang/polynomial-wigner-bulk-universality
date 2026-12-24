import PolynomialWigner.ActualNegligibleRemainder

/-! Original one-resolvent events control the entire actual Taylor box. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil

/-- Replacing a small entry by any other entry in the same disk preserves
entrywise inverse bounds. The support size depends only on the pencil. -/
theorem hermitian_replacement_from_original {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (ζ : ℂ) (hζ : ζ.im ≠ 0)
    (a : EntryIndex k N) (z : EntryIndex k N → ℂ) (x : ℂ)
    (M K ρ : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hG : ∀ i j, ‖((P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤ M)
    (hz : ‖z a‖ ≤ ρ) (hx : ‖x‖ ≤ ρ)
    (hsmall : (((2*(d+1) : ℕ) : ℝ)^2)*M*(8*K*ρ) ≤ 1/2)
    (hcorrection : 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(8*K*ρ) ≤ 1) :
    ∀ i j, ‖((P.evaluate ζ (hermitianMatricesFromEntries
      (replaceEntry a x (fun j : OtherEntry a => z j))))⁻¹) i j‖ ≤ 2*M := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let A := P.evaluate ζ (hermitianMatricesFromEntries z)
  let H := P.evaluate ζ (hermitianMatricesFromEntries (replaceEntry a x (fun j : OtherEntry a => z j)))
  have huA : IsUnit A := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (hP N _ ζ (hermitianMatricesFromEntries_hermitian _) hζ).1
  have huH : IsUnit H := P.evaluate_hermitianReplaceEntry_isUnit p hP ζ hζ a x _
  have hrep : replaceEntry a (z a) (fun j : OtherEntry a => z j) = z := by
    exact replaceEntry_original (fun j (_ : Unit) => z j) a ()
  have he : H = A - P.hermitianEntryPerturbation a (x-z a) := by
    have ha := P.evaluate_hermitianReplaceEntry ζ a (z a) (fun j : OtherEntry a => z j)
    rw [hrep] at ha
    dsimp [H,A]
    rw [ha,P.evaluate_hermitianReplaceEntry]
    simp only [Pencil.hermitianEntryPerturbation,Pencil.actualHermitianDirections,
      Bool.false_eq_true,↓reduceIte,Complex.sub_re,Complex.sub_im,sub_smul]
    abel
  have hcard : ((actualEntrySupport (d := d) a).card : ℝ) ≤ (2*(d+1) : ℕ) := by
    exact_mod_cast actualEntrySupport_card_le (d := d) a
  apply supported_inverse_entry_le_twice (actualEntrySupport (d := d) a) A A⁻¹
    (P.hermitianEntryPerturbation a (x-z a)) H⁻¹ M (8*K*ρ) hM (by positivity)
  · rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.inverse_mul_cancel A huA
  · rw [←he,Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.mul_inverse_cancel H huH
  · exact P.hermitianEntryPerturbation_mul_projection a _
  · exact P.projection_mul_hermitianEntryPerturbation a _
  · exact hG
  · intro i j
    apply (P.hermitianEntryPerturbation_entry_le a (x-z a) K hK hKentries i j).trans
    calc
      4*K*‖x-z a‖ ≤ 4*K*(ρ+ρ) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hx hz)) (by positivity)
      _ = _ := by ring
  · apply le_trans _ hsmall
    gcongr
  · apply le_trans _ hcorrection
    gcongr

/-- On an original resolvent event, a small entry controls every point of its
real-coordinate Taylor square simultaneously. -/
theorem hermitian_replacement_box_from_original {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (ζ : ℂ) (hζ : ζ.im ≠ 0)
    (a : EntryIndex k N) (z : EntryIndex k N → ℂ)
    (M K ρ : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hG : ∀ i j, ‖((P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤ M)
    (hz : ‖z a‖ ≤ ρ)
    (hsmall : (((2*(d+1) : ℕ) : ℝ)^2)*M*(8*K*ρ) ≤ 1/2)
    (hcorrection : 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(8*K*ρ) ≤ 1) :
    ∀ t ∈ entryUnitSquare, ∀ i j,
      ‖((P.evaluate ζ (hermitianMatricesFromEntries (contractEntry a z t)))⁻¹) i j‖ ≤ 2*M := by
  intro t ht
  have he : contractEntry a z t =
      replaceEntry a (⟨t.1*(z a).re,t.2*(z a).im⟩ : ℂ) (fun j : OtherEntry a => z j) := by
    funext j
    by_cases h : j=a
    · subst j; simp [contractEntry]
    · simp [contractEntry,replaceEntry,h]
  rw [he]
  exact P.hermitian_replacement_from_original p hP ζ hζ a z _ M K ρ hM hK hρ hN
    hKentries hG hz ((complex_contract_norm_le (z a) t ht).trans hz) hsmall hcorrection

end Pencil

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Every entry lies in the same fixed disk. The event is imposed on the
original independent entry tuple, including the actual diagonal entries. -/
def entryDiskEvent (N : ℕ) (ρ : ℝ) : Set Ω :=
  {ω | ∀ a : EntryIndex k N, ‖W.entryTuple N ω a‖ ≤ ρ}

theorem measurableSet_entryDiskEvent (N : ℕ) (ρ : ℝ) :
    MeasurableSet (W.entryDiskEvent N ρ) := by
  simp only [entryDiskEvent,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro a
  exact measurableSet_le (((measurable_pi_apply a).comp (W.measurable_entryTuple N)).norm)
    measurable_const

/-- Actual entry moments imply an arbitrarily small tail uniformly in the
chosen independent entry, at every fixed positive cutoff. -/
theorem entry_fixed_cutoff_tail [IsProbabilityMeasure μ] (ρ : ℝ) (hρ : 0 < ρ) (q : ℕ) :
    ∀ᶠ N in atTop, ∀ a : EntryIndex k N,
      μ.real {ω | ρ < ‖W.entryTuple N ω a‖} ≤ ((N : ℝ)^q)⁻¹ := by
  let A := W.entryMomentConstant (2*(q+1))/ρ^(2*(q+1))
  have hlarge : ∀ᶠ N : ℕ in atTop, A ≤ (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  filter_upwards [hlarge,eventually_ge_atTop 1] with N hA hN a
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hp := W.entry_large_probability N (by omega) a.1 a.2.1.1 a.2.1.2
    (2*(q+1)) (ρ*Real.sqrt N) (by positivity)
  have he : (Real.sqrt N)⁻¹*(ρ*Real.sqrt N)=ρ := by field_simp
  rw [he] at hp
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_ofReal (div_nonneg (W.entryMomentConstant_nonneg _) (by positivity))] at hr
  change μ.real {ω | ρ < ‖W.entryTuple N ω a‖} ≤ _ at hr
  apply hr.trans
  calc
    W.entryMomentConstant (2*(q+1))/(ρ*Real.sqrt N)^(2*(q+1)) =
        A*((N : ℝ)^(q+1))⁻¹ := by
      rw [mul_pow,pow_mul (Real.sqrt N) 2 (q+1),Real.sq_sqrt hNpos.le]
      dsimp [A]
      field_simp
    _ ≤ (N : ℝ)*((N : ℝ)^(q+1))⁻¹ := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

/-- The union over all actual independent entries still has an overwhelming
fixed-disk event; the quadratic number of entries is absorbed explicitly. -/
theorem entryDiskEvent_overwhelming [IsProbabilityMeasure μ] (ρ : ℝ) (hρ : 0 < ρ) (q : ℕ) :
    ∀ᶠ N in atTop, μ.real (W.entryDiskEvent N ρ)ᶜ ≤ ((N : ℝ)^q)⁻¹ := by
  filter_upwards [W.entry_fixed_cutoff_tail ρ hρ (q+3),eventually_ge_atTop (max k 1)]
    with N htail hN
  have hNk : (k : ℝ) ≤ N := by exact_mod_cast (le_max_left k 1).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : (W.entryDiskEvent N ρ)ᶜ = ⋃ a : EntryIndex k N, {ω | ρ < ‖W.entryTuple N ω a‖} := by
    ext ω
    simp only [entryDiskEvent,Set.mem_compl_iff,Set.mem_setOf_eq,not_forall,not_le,Set.mem_iUnion]
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    (∑ a : EntryIndex k N, μ.real {ω | ρ < ‖W.entryTuple N ω a‖}) ≤
        (Fintype.card (EntryIndex k N) : ℝ)*((N : ℝ)^(q+3))⁻¹ := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => htail a)
    _ ≤ ((k*N^2 : ℕ) : ℝ)*((N : ℝ)^(q+3))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryIndex_le k N) (by positivity)
    _ ≤ (N : ℝ)^3*((N : ℝ)^(q+3))⁻¹ := by
      push_cast
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hNk (sq_nonneg (N : ℝ))]
    _ = _ := by rw [pow_add]; field_simp; ring

/-- Intersecting the original overwhelming event with the actual entry disk
retains every inverse-power probability bound. -/
theorem intersect_entryDiskEvent_overwhelming [IsProbabilityMeasure μ]
    (O : ℕ → Set Ω) (ρ : ℝ) (hρ : 0 < ρ)
    (hO : ∀ q : ℕ, ∀ᶠ N in atTop, μ.real (O N)ᶜ ≤ ((N : ℝ)^q)⁻¹) (q : ℕ) :
    ∀ᶠ N in atTop, μ.real (O N ∩ W.entryDiskEvent N ρ)ᶜ ≤ ((N : ℝ)^q)⁻¹ := by
  filter_upwards [hO (q+1),W.entryDiskEvent_overwhelming ρ hρ (q+1),eventually_ge_atTop 2]
    with N h₁ h₂ hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [Set.compl_inter]
  apply (measureReal_union_le _ _).trans
  calc
    _ ≤ 2*((N : ℝ)^(q+1))⁻¹ := by linarith
    _ ≤ (N : ℝ)*((N : ℝ)^(q+1))⁻¹ := mul_le_mul_of_nonneg_right hN2 (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

/-- The full actual cumulant remainder is negligible using only original
one-resolvent events. Entry replacement events and their probability losses
are derived from Wigner moments and the fixed-support resolvent identity. -/
theorem actual_moment_remainder_negligible_of_original [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d)) (m D : ℕ)
    (φ : ∀ N, Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C M K CB P₀ ρ : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀) (hρ : 0 < ρ)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional (φ N) (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ S ∈ T::l, ∀ N, 0 < N → ∀ (z : EntryIndex k N → ℂ) (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r)
    (O : ℕ → Set Ω) (hOm : ∀ N, MeasurableSet (O N))
    (hgood : ∀ N, 0 < N → ∀ ω, ω ∈ O N → ∀ S ∈ T::l, ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (fun r => W.X N r ω))⁻¹) i j‖ ≤ M)
    (hsmall : (((2*(d+1) : ℕ) : ℝ)^2)*M*(8*K*ρ) ≤ 1/2)
    (hcorrection : 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(8*K*ρ) ≤ 1)
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ.real (O N)ᶜ ≤ ((N : ℝ)^q)⁻¹) :
    let L := 2*((2*m+2)+D+3)
    ∀ᶠ N in atTop,
      ‖W.actualMomentCumulantResidual P p hP T l m L (φ N)‖ ≤ ((N : ℝ)^D)⁻¹ := by
  apply W.actual_moment_cumulant_remainder_negligible P p hP T l m D φ C (2*M) K CB P₀ r
    hC (by positivity) hK hCB hP₀ hKentries hB hD hφ hrough
    (fun N _ => O N ∩ W.entryDiskEvent N ρ)
    (fun N => μ.real (O N ∩ W.entryDiskEvent N ρ)ᶜ)
    (fun _ => ENNReal.toReal_nonneg)
    (fun N _ => (hOm N).inter (W.measurableSet_entryDiskEvent N ρ))
  · intro N hN v ω hω t ht S hS b i j
    have hz : (if b then S.zt else S.zs).im ≠ 0 := by cases b <;> simp [S.hs,S.ht]
    apply P.hermitian_replacement_box_from_original p hP _ hz v.1 (W.entryTuple N ω)
      M K ρ hM hK hρ.le hN hKentries _ (hω.2 v.1) hsmall hcorrection t ht i j
    intro i j
    simpa only [W.hermitianMatricesFromEntries_entryTuple] using hgood N hN ω hω.1 S hS b i j
  · intro N v
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact le_rfl
  · exact W.intersect_entryDiskEvent_overwhelming O ρ hρ htail

end WignerInput
end PolynomialWigner
