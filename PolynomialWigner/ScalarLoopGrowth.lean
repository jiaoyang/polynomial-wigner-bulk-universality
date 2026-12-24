import PolynomialWigner.ScalarContractionGrowth
import PolynomialWigner.ScalarLoopCorrection

/-! Uniform polynomial growth of the corrected finite-size scalar loop.
The bounds use its actual quadratic, transpose, interaction and diagonal
contractions, and constants are chosen before the matrix dimension. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 1600000

/-- A finite product and every product with one factor removed have the same
rough polynomial bound once the common bound is at least one. -/
theorem scalarLoopExpression_bound {n : ℕ} (β : Beta) (Q T : ℂ)
    (I s : Fin n → ℂ) (A U : ℝ) (hA : 0≤A) (hU : 1≤U)
    (hQ : ‖Q‖≤A) (hT : ‖T‖≤A) (hI : ∀ j,‖I j‖≤A)
    (hs : ∀ j,‖s j‖≤U) :
    ‖scalarLoopExpression β Q T I s‖≤(2+n:ℝ)*A*U^n := by
  classical
  have hprod (t : Finset (Fin n)) : ‖∏ j∈t,s j‖≤U^n := by
    apply (Finset.norm_prod_le _ _).trans
    calc
      _ ≤ ∏ _j∈t,U := Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hs j)
      _ = U^t.card := by simp
      _ ≤ U^n := pow_le_pow_right₀ hU (by simpa using Finset.card_le_card (Finset.subset_univ t))
  have hb : ‖(2-β.value)/β.value‖≤1 := by cases β <;> norm_num [Beta.value]
  unfold scalarLoopExpression
  apply (norm_add_le _ _).trans
  calc
    _ ≤ (A+1*A)*U^n+∑ _j : Fin n,A*U^n := by
      apply add_le_add
      · apply (norm_mul_le _ _).trans
        apply mul_le_mul _ (hprod Finset.univ) (norm_nonneg _) (by positivity)
        exact (norm_add_le _ _).trans (add_le_add hQ ((norm_mul_le _ _).trans
          (mul_le_mul hb hT (norm_nonneg _) (by positivity))))
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        exact (norm_mul_le _ _).trans (mul_le_mul (hI j) (hprod (Finset.univ.erase j))
          (norm_nonneg _) hA)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

namespace Pencil
variable {k d : ℕ} (P : Pencil k d)

/-- The spectral constant has a uniform entry-sum bound on bounded sets. -/
theorem constant_entry_sum_bound (ζ : ℂ) (Z : ℝ) (hζ : ‖ζ‖≤Z) :
    (∑ a,∑ b,‖P.constant ζ a b‖)≤(∑ a,∑ b,‖P.K₀ a b‖)+Z := by
  calc
    _ ≤ ∑ a,∑ b,(‖P.K₀ a b‖+‖ζ‖*‖distinguished d a b‖) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simpa only [Pencil.constant,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,norm_mul]
        using norm_sub_le (P.K₀ a b) (ζ*distinguished d a b)
    _ = (∑ a,∑ b,‖P.K₀ a b‖)+‖ζ‖ := by
      have hd (a b : Fin (d+1)) : ‖distinguished d a b‖ = if a=0 then (if b=0 then 1 else 0) else 0 := by
        simp only [distinguished]; split_ifs <;> simp_all
      simp_rw [Finset.sum_add_distrib,hd]
      simp
    _ ≤ _ := add_le_add_left hζ _

end Pencil
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- All channels in the corrected loop have a common polynomial bound in
actual resolvent entries. This includes arbitrary auxiliary parameters. -/
theorem correctedScalarLoopExpression_entry_bound {d n : ℕ} (P : Pencil k d)
    (σ : ℂ) (Q Q₀ B : ℝ) (hQ : 0≤Q) (hQ₀ : 0≤Q₀) (hB : 0≤B)
    (hK : ∀ r,(∑ a,∑ b,‖P.K r a b‖)≤Q) :
    ∃ A : ℝ,0≤A ∧ ∀ N,0<N →∀ (ζ : ℂ) (S : Fin n → SingleResolventTraceData d)
      (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (M : ℝ),1≤M →
      (∑ a,∑ b,‖P.constant ζ a b‖)≤Q₀ →
      (∀ j,‖(S j).scale‖*(∑ a,∑ b,‖(S j).B a b‖)≤B) →
      (∀ j,‖(S j).shift‖≤B) →
      (∀ i j,‖((P.evaluate ζ X)⁻¹) i j‖≤M) →
      (∀ s i j,‖((P.evaluate (S s).z X)⁻¹) i j‖≤M) →
      ‖W.correctedScalarLoopExpression P ζ σ S X‖≤A*M^(n+3) := by
  obtain ⟨CQ,hCQ,hdiagQ⟩ := W.scalarDiagonalCorrection_bound P Q hQ hK
  obtain ⟨CI,hCI,hdiagI⟩ := W.scalarInteractionDiagonalCorrection_bound P σ Q hQ hK
  let A₀ : ℝ := (d+1:ℕ)+Q₀+(k:ℝ)*Q^2+CQ+(2*k:ℝ)*Q^2*‖σ‖⁻¹+CI
  have hA₀ : 0≤A₀ := by dsimp [A₀]; positivity
  let D : ℝ := max 1 (2*B)
  have hD : 1≤D := le_max_left _ _
  refine ⟨(2+n:ℝ)*A₀*D^n,by positivity,?_⟩
  intro N hN ζ S X M hM hK₀ hBcoeff hshift hG hH
  have hMn : 0≤M := zero_le_one.trans hM
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hM1 : M≤M^3 := by simpa using pow_le_pow_right₀ hM (show 1≤3 by omega)
  have hM2 : M^2≤M^3 := pow_le_pow_right₀ hM (by omega)
  have hM3 : 1≤M^3 := one_le_pow₀ hM
  let G := P.physicalResolvent ζ X
  let H := fun j=>P.physicalResolvent (S j).z X
  have hg (i j : Fin N) (a b : Fin (d+1)) : ‖G i j a b‖≤M := hG (a,i) (b,j)
  have hh (s : Fin n) (i j : Fin N) (a b : Fin (d+1)) : ‖H s i j a b‖≤M := hH s (a,i) (b,j)
  have hQbase := P.quadraticDefect_entry_bound ζ G Q₀ Q M hQ hMn hN hK₀ hK (fun i=>hg i i)
  have hQdiag := (hdiagQ N hN G M hMn (fun i=>hg i i)).trans
    (div_le_self (by positivity) hn)
  have hIbase (j : Fin n) := P.scalarInteraction_entry_bound β σ G (H j) Q M hQ hMn hN hK hg (hh j)
  have hIdiag (j : Fin n) := (hdiagI N hN G (H j) M hMn hg (hh j)).trans
    (div_le_self (by positivity) hn)
  have hT := P.scalarTransposeContraction_entry_bound G Q M hQ hMn hN hK hg
  have hqc : ‖quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K)
      (physicalBlockMean (N:ℂ)⁻¹ G)+W.scalarDiagonalCorrection P G‖≤A₀*M^3 := by
    apply ((norm_add_le _ _).trans (add_le_add hQbase hQdiag)).trans
    have hc : (d+1:ℝ)≤(d+1:ℝ)*M^3 := le_mul_of_one_le_right (by positivity) hM3
    have hl := mul_le_mul_of_nonneg_left hM1 hQ₀
    have hq := mul_le_mul_of_nonneg_left hM2 (show 0≤(k:ℝ)*Q^2 by positivity)
    have hd := mul_le_mul_of_nonneg_left hM2 hCQ
    dsimp [A₀]
    simp only [Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg (show 0≤(2*k:ℝ)*Q^2*‖σ‖⁻¹+CI by positivity) (show 0≤M^3 by positivity)]
  have htc : ‖P.scalarTransposeContraction G‖≤A₀*M^3 := by
    apply hT.trans
    have he : (k:ℝ)*Q^2≤A₀ := by
      have hx : 0≤(2*k:ℝ)*Q^2*‖σ‖⁻¹ := by positivity
      dsimp [A₀]; linarith [show 0≤((d+1:ℕ):ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right he (by positivity))
  have hic (j : Fin n) : ‖P.scalarInteraction β σ G (H j)+
      W.scalarInteractionDiagonalCorrection P σ G (H j)‖≤A₀*M^3 := by
    apply ((norm_add_le _ _).trans (add_le_add (hIbase j) (hIdiag j))).trans
    have he : (2*k:ℝ)*Q^2*‖σ‖⁻¹+CI≤A₀ := by
      dsimp [A₀]; linarith [show 0≤(k:ℝ)*Q^2 by positivity,show 0≤((d+1:ℕ):ℝ) by positivity]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right he (show 0≤M^3 by positivity)
  have hs (j : Fin n) : ‖(S j).matrixValue P X‖≤D*M := by
    apply ((S j).matrixValue_bound P X M B hMn hN (hBcoeff j) (hshift j) (hH j)).trans
    have hb : B*M+B≤(2*B)*M := by nlinarith
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hMn)
  rw [W.correctedScalarLoopExpression_eq_shifted]
  apply (scalarLoopExpression_bound β _ _ _ _ (A₀*M^3) (D*M) (by positivity)
    (one_le_mul_of_one_le_of_one_le hD hM) hqc htc hic hs).trans_eq
  rw [mul_pow,pow_add]
  ring

/-- Uniform entry growth of the actual generalized inverses implies uniform
polynomial envelope growth of the full corrected scalar loop. -/
theorem correctedScalarLoopExpression_uniform_growth {d n : ℕ} (P : Pencil k d)
    (σ : ℂ) (ζ : ℕ → ℂ) (S : ℕ → Fin n → SingleResolventTraceData d)
    (C Z B : ℝ) (r : ℕ) (hZ : 0≤Z) (hBnonneg : 0≤B)
    (hζ : ∀ N,‖ζ N‖≤Z)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (hζrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (hrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r) :
    ∃ A : ℝ,0≤A ∧ ∃ t : ℕ,∀ N,0<N →∀ z : EntryIndex k N → ℂ,
      ‖W.correctedScalarLoopExpression P (ζ N) σ (S N) (hermitianMatricesFromEntries z)‖≤
        A*((N:ℝ)*entryNormEnvelope z)^t := by
  let Q : ℝ := ∑ r,∑ a,∑ b,‖P.K r a b‖
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hK (r : Fin k) : (∑ a,∑ b,‖P.K r a b‖)≤Q := by
    dsimp [Q]
    exact Finset.single_le_sum (f:=fun s : Fin k=>∑ a,∑ b,‖P.K s a b‖)
      (fun s _=>by positivity) (Finset.mem_univ r)
  let Q₀ : ℝ := (∑ a,∑ b,‖P.K₀ a b‖)+Z
  have hQ₀ : 0≤Q₀ := by dsimp [Q₀]; positivity
  obtain ⟨A,hA,hb⟩ := W.correctedScalarLoopExpression_entry_bound (n:=n) P σ Q Q₀ B hQ hQ₀ hBnonneg hK
  refine ⟨A*(max 1 C)^(n+3),by positivity,r*(n+3),?_⟩
  intro N hN z
  let R := (N:ℝ)*entryNormEnvelope z
  have hR : 1≤R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (entryNormEnvelope_one_le z)
  have hM : 1≤max 1 C*R^r := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR)
  have hg := hb N hN (ζ N) (S N) (hermitianMatricesFromEntries z) (max 1 C*R^r) hM
    (P.constant_entry_sum_bound (ζ N) Z (hζ N)) (hB N) (hshift N)
    (fun i j=>(hζrough N hN z i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (fun s i j=>(hrough N hN z s i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  exact hg.trans_eq (by dsimp [R]; rw [mul_pow,←pow_mul]; ring)

end WignerInput
end PolynomialWigner
