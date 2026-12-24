import PolynomialWigner.MicroscopicSpectralRealization
import PolynomialWigner.MinimalDeterministicAssembly
import PolynomialWigner.CanonicalMesoscopicScale

/-! Total families of genuine microscopic scalar traces, and compact-parameter
rough inverse bounds derived from the constructed minimal pencil. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The harmless default makes the spectral parameter total at dimension
zero and at parameters outside the domain of the hierarchy. -/
def guardedSpectralParameter (N : ℕ) (E σ : ℝ) (w : ℂ) : ℂ :=
  if N≠0 ∧ σ≠0 ∧ w.im≠0 then spectralParameter N E σ w else Complex.I

theorem guardedSpectralParameter_im_ne (N : ℕ) (E σ : ℝ) (w : ℂ) :
    (guardedSpectralParameter N E σ w).im≠0 := by
  unfold guardedSpectralParameter
  split_ifs with h
  · rw [spectralParameter_im]
    exact div_ne_zero h.2.2 (mul_ne_zero (by exact_mod_cast h.1) h.2.1)
  · simp

theorem guardedSpectralParameter_eq (N : ℕ) (E σ : ℝ) (w : ℂ)
    (hN : N≠0) (hσ : σ≠0) (hw : w.im≠0) :
    guardedSpectralParameter N E σ w=spectralParameter N E σ w := by
  unfold guardedSpectralParameter
  rw [if_pos (show N≠0 ∧ σ≠0 ∧ w.im≠0 from ⟨hN,hσ,hw⟩)]

def microscopicScalarTrace (d N : ℕ) (E σ U : ℝ) (w : ℂ) : SingleResolventTraceData d where
  z := guardedSpectralParameter N E σ w
  hz := guardedSpectralParameter_im_ne N E σ w
  B := distinguished d
  scale := (σ:ℂ)⁻¹
  shift := -((U/σ:ℝ):ℂ)

theorem microscopicScalarTrace_matrixValue {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (E σ U : ℝ) (w : ℂ) (hN : N≠0) (hσ : σ≠0) (hw : w.im≠0) :
    (microscopicScalarTrace d N E σ U w).matrixValue P X=
      microscopicResolvent
        (rescaledParticles (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues E σ)
        (U/σ) w := by
  have hz : (spectralParameter N E σ w).im≠0 := by
    rw [spectralParameter_im]
    exact div_ne_zero hw (mul_ne_zero (by exact_mod_cast hN) hσ)
  have he : microscopicScalarTrace d N E σ U w=SingleResolventTraceData.microscopic d N E σ U w hz := by
    simp only [microscopicScalarTrace,SingleResolventTraceData.microscopic,
      guardedSpectralParameter_eq N E σ w hN hσ hw]
  rw [he]
  exact SingleResolventTraceData.microscopic_matrixValue P p hp hP X hX E σ U w hN hσ hz

theorem compact_guardedSpectralParameter_bounds (E σ : ℝ) (hσ : σ≠0)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) :
    ∃ Z A : ℝ,0 ≤ Z ∧ 0 ≤ A ∧
      (∀N,∀w∈K,‖guardedSpectralParameter N E σ w‖≤Z) ∧
      (∀N,0<N →∀w∈K,|(guardedSpectralParameter N E σ w).im|⁻¹≤A*(N:ℝ)) := by
  obtain ⟨R,hR⟩ := (hK.image continuous_norm).bddAbove
  have hc : ContinuousOn (fun w : ℂ=>|w.im|⁻¹) K :=
    Complex.continuous_im.abs.continuousOn.inv₀ (fun w hw=>abs_ne_zero.mpr (hoff w hw))
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn hc).bddAbove
  have hσp : 0 < |σ| := abs_pos.mpr hσ
  refine ⟨1 + |E| + |R| / |σ|,|σ| * |B|,by positivity,by positivity,?_,?_⟩
  · intro N w hw
    by_cases hN : N=0
    · simp only [guardedSpectralParameter,hN,ne_eq,not_true_eq_false,false_and,if_false,Complex.norm_I]
      linarith [abs_nonneg E,div_nonneg (abs_nonneg R) (abs_nonneg σ)]
    · rw [guardedSpectralParameter_eq N E σ w hN hσ (hoff w hw)]
      have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
      have hwR : ‖w‖≤|R| := (hR ⟨w,hw,rfl⟩).trans (le_abs_self R)
      have hd : ‖w‖/((N:ℝ)*|σ|)≤|R| / |σ| := by
        exact (div_le_div_of_nonneg_left (norm_nonneg w) hσp
          (le_mul_of_one_le_left hσp.le hn)).trans
            (div_le_div_of_nonneg_right hwR hσp.le)
      have hb := norm_add_le (spectralParameter N E σ w-(E:ℂ)) (E:ℂ)
      rw [sub_add_cancel,spectralParameter_norm_sub,Complex.norm_real,Real.norm_eq_abs] at hb
      linarith
  · intro N hN w hw
    rw [guardedSpectralParameter_eq N E σ w (Nat.ne_of_gt hN) hσ (hoff w hw),
      spectralParameter_im,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N),inv_div]
    have hb : |w.im|⁻¹≤|B| := (hB ⟨w,hw,rfl⟩).trans (le_abs_self B)
    calc
      _ = ((N:ℝ)*|σ|)*|w.im|⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ ((N:ℝ)*|σ|)*|B| := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring

theorem MinimalDeterministicData.microscopic_inverse_growth
    {k d : ℕ} {p : NCPolynomial k} {hp : SelfAdjointPolynomial p}
    {P : Pencil k d} {D : DysonData P} (A : MinimalDeterministicData p hp P D)
    {ι : Type*} [Fintype ι] (E σ : ℝ) (hσ : σ≠0)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ι → ℕ → K) :
    ∃ C : ℝ,0 ≤ C ∧ ∃r : ℕ,∀N,0<N →∀z : EntryIndex k N → ℂ,∀s i j,
      ‖((P.evaluate (guardedSpectralParameter N E σ (v s N)) (hermitianMatricesFromEntries z))⁻¹) i j‖≤
        C*((N:ℝ)*entryNormEnvelope z)^r := by
  obtain ⟨Z,B,hZ,hB,_,hb⟩ := compact_guardedSpectralParameter_bounds E σ hσ K hK hoff
  have hg (s : ι) := A.uniform_inverse_growth
    (fun N=>guardedSpectralParameter N E σ (v s N))
    (fun N=>guardedSpectralParameter_im_ne N E σ (v s N)) B hB 1
    (fun N hN=>by simpa only [pow_one] using hb N hN (v s N) (v s N).property)
  obtain ⟨C,hC,r,hr⟩ := uniformEntryBound_finite_family
    (fun s N (z : EntryIndex k N → ℂ)=>
      (P.evaluate (guardedSpectralParameter N E σ (v s N)) (hermitianMatricesFromEntries z))⁻¹) hg
  exact ⟨C,hC,r,fun N hN z s i j=>hr s N hN z i j⟩

end PolynomialWigner
