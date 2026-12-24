import PolynomialWigner_Paper.Guard
import PolynomialWigner.ScalarLoopMoments

/-! The diagonal variance correction, with its extra inverse power of N.
Continuity adapted from ScalarLoopMoments. -/
noncomputable section
open MeasureTheory Filter
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000
variable {N k d n : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (W : WignerInput k β Ω μ)

def diagSD (P : Pencil k d) (ζ σ : ℂ) (S : Fin n → SingleResolventTraceData d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :=
  W.scalarLoopDiagonalExpression P σ (P.physicalResolvent ζ X)
    (fun j => P.physicalResolvent (S j).z X) (fun j => (S j).matrixValue P X)

theorem continuousDiag {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (ζ σ : ℂ) (hζ : ζ.im≠0)
    (S : Fin n → SingleResolventTraceData d) :
    Continuous (fun z : EntryIndex k N → ℂ=>
      diagSD W P ζ σ S (hermitianMatricesFromEntries z)) := by
  have hg (w : ℂ) (hw : w.im≠0) : Continuous (fun z : EntryIndex k N → ℂ=>
      P.physicalResolvent w (hermitianMatricesFromEntries z)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact (continuous_apply (b,j)).comp ((continuous_apply (a,i)).comp
      (P.continuous_inverse_evaluate_hermitian p hP w hw))
  let G := fun z : EntryIndex k N → ℂ=>P.physicalResolvent ζ (hermitianMatricesFromEntries z)
  let H := fun (j : Fin n) (z : EntryIndex k N → ℂ)=>P.physicalResolvent (S j).z (hermitianMatricesFromEntries z)
  let sv := fun (j : Fin n) (z : EntryIndex k N → ℂ)=>(S j).matrixValue P (hermitianMatricesFromEntries z)
  have hG : Continuous G := hg ζ hζ
  have hH (j : Fin n) : Continuous (H j) := hg (S j).z (S j).hz
  have hs (j : Fin n) : Continuous (sv j) := (S j).continuous_matrixValue P p hP (N:=N)
  have hblock (A : (EntryIndex k N → ℂ) → Matrix (Fin N) (Fin N) (InternalMatrix d))
      (ha : Continuous A) (i j : Fin N) : Continuous (fun z=>A z i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp ha)
  have hint (A : (EntryIndex k N → ℂ) → Matrix (Fin N) (Fin N) (InternalMatrix d))
      (ha : Continuous A) (r : Fin k) : Continuous (fun z=>P.internalTraceMatrix r (A z)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_const.matrix_mul (hblock A ha i j)).matrix_trace
  have hHJH (j : Fin n) : Continuous (fun z=>H j z*physicalLift (n:=Fin N) (distinguished d)*H j z) :=
    ((hH j).matrix_mul continuous_const).matrix_mul (hH j)
  have hDQ : Continuous (fun z=>W.scalarDiagonalCorrection P (G z)) := by
    apply continuous_const.mul
    apply continuous_finset_sum
    intro r _
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((((continuous_const.matrix_mul (hblock G hG i i)).matrix_mul continuous_const).matrix_mul
      (hblock G hG i i)).matrix_trace)
  have hDI (j : Fin n) : Continuous (fun z=>W.scalarInteractionDiagonalCorrection P σ (G z) (H j z)) := by
    apply continuous_const.mul
    apply continuous_finset_sum
    intro r _
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul (((continuous_apply i).comp ((continuous_apply i).comp (hint G hG r))).mul
      ((continuous_apply i).comp ((continuous_apply i).comp (hint _ (hHJH j) r))))
  have hprod (t : Finset (Fin n)) : Continuous (fun z=>∏ j∈t,sv j z) :=
    continuous_finset_prod _ (fun j _=>hs j)
  exact ((hDQ.mul (hprod Finset.univ)).add
    (continuous_finset_sum _ (fun j _=>(hDI j).mul (hprod (Finset.univ.erase j)))))

theorem diagBound {d n : ℕ} (P : Pencil k d)
    (σ : ℂ) (Q B : ℝ) (hQ : 0≤Q) (hB : 0≤B)
    (hK : ∀ r,(∑ a,∑ b,‖P.K r a b‖)≤Q) :
    ∃ A : ℝ,0≤A ∧ ∀ N,0<N →∀ (ζ : ℂ) (S : Fin n → SingleResolventTraceData d)
      (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (M : ℝ),1≤M →
      (∀ j,‖(S j).scale‖*(∑ a,∑ b,‖(S j).B a b‖)≤B) →
      (∀ j,‖(S j).shift‖≤B) →
      (∀ i j,‖((P.evaluate ζ X)⁻¹) i j‖≤M) →
      (∀ s i j,‖((P.evaluate (S s).z X)⁻¹) i j‖≤M) →
      ‖diagSD W P ζ σ S X‖≤A*M^(n+3)/(N:ℝ) := by
  obtain ⟨CQ,hCQ,hdiagQ⟩ := W.scalarDiagonalCorrection_bound P Q hQ hK
  obtain ⟨CI,hCI,hdiagI⟩ := W.scalarInteractionDiagonalCorrection_bound P σ Q hQ hK
  let A₀ := CQ+CI
  have hA₀ : 0 ≤ A₀ := add_nonneg hCQ hCI
  let D : ℝ := max 1 (2*B)
  have hD : 1≤D := le_max_left _ _
  refine ⟨(2+n:ℝ)*A₀*D^n,by positivity,?_⟩
  intro N hN ζ S X M hM hBcoeff hshift hG hH
  have hMn : 0≤M := zero_le_one.trans hM
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hM1 : M≤M^3 := by simpa using pow_le_pow_right₀ hM (show 1≤3 by omega)
  have hM2 : M^2≤M^3 := pow_le_pow_right₀ hM (by omega)
  have hM3 : 1≤M^3 := one_le_pow₀ hM
  let G := P.physicalResolvent ζ X
  let H := fun j=>P.physicalResolvent (S j).z X
  have hg (i j : Fin N) (a b : Fin (d+1)) : ‖G i j a b‖≤M := hG (a,i) (b,j)
  have hh (s : Fin n) (i j : Fin N) (a b : Fin (d+1)) : ‖H s i j a b‖≤M := hH s (a,i) (b,j)
  have hs (j : Fin n) : ‖(S j).matrixValue P X‖≤D*M := by
    apply ((S j).matrixValue_bound P X M B hMn hN (hBcoeff j) (hshift j) (hH j)).trans
    have hb : B*M+B≤(2*B)*M := by nlinarith
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hMn)

  have hq : ‖W.scalarDiagonalCorrection P G‖ ≤ A₀*M^3/(N:ℝ) :=
    (hdiagQ N hN G M hMn (fun i=>hg i i)).trans (div_le_div_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hCI) hM2 (sq_nonneg _) hA₀) (by positivity))
  have hi (j) : ‖W.scalarInteractionDiagonalCorrection P σ G (H j)‖ ≤ A₀*M^3/(N:ℝ) :=
    (hdiagI N hN G (H j) M hMn hg (hh j)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCQ) (by positivity)) (by positivity))
  have h := scalarLoopExpression_bound β _ 0 _ _ (A₀*M^3/(N:ℝ)) (D*M)
    (by positivity) (one_le_mul_of_one_le_of_one_le hD hM) hq (by simp; positivity) hi hs
  rw [scalarLoopExpression,mul_zero,add_zero] at h
  apply h.trans_eq
  rw [mul_pow,pow_add]
  ring

#print axioms diagBound
end PolynomialWigner.Paper45
