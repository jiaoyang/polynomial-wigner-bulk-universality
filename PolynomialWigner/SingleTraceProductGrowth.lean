import PolynomialWigner.ActualSingleProductJets
import PolynomialWigner.CumulantChannelMoments

/-! Uniform rough growth and genuine moments of the scalar product F. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace SingleResolventTraceData
variable {k d N : ℕ} (S : SingleResolventTraceData d) (P : Pencil k d)

theorem matrixValue_bound (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (M B : ℝ) (hM : 0≤M) (hN : 0<N)
    (hB : ‖S.scale‖*(∑ i,∑ j,‖S.B i j‖)≤B) (hshift : ‖S.shift‖≤B)
    (hG : ∀ i j,‖((P.evaluate S.z X)⁻¹) i j‖≤M) :
    ‖S.matrixValue P X‖≤B*M+B := by
  have hh := projectedPhysicalTrace_entry_bound N hN S.B (P.evaluate S.z X)⁻¹ M hM hG
  have he : S.matrixValue P X=S.scale*projectedPhysicalTrace (N:ℂ)⁻¹ S.B (P.evaluate S.z X)⁻¹+S.shift := rfl
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hB hM)) hshift

theorem continuous_matrixValue (p : NCPolynomial k) (hP : P.Realizes p) :
    Continuous (fun z : EntryIndex k N → ℂ=>S.matrixValue P (hermitianMatricesFromEntries z)) :=
  (continuous_const.mul ((projectedPhysicalTrace (N:ℂ)⁻¹ S.B).continuous.comp
    (P.continuous_inverse_evaluate_hermitian p hP S.z S.hz))).add continuous_const
end SingleResolventTraceData

theorem continuous_singleTraceProductValue {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (l : List (SingleResolventTraceData d)) :
    Continuous (fun z : EntryIndex k N → ℂ=>singleTraceProductValue P l (hermitianMatricesFromEntries z)) := by
  induction l with
  | nil => exact continuous_const
  | cons S l ih => exact (S.continuous_matrixValue P p hP).mul ih

theorem singleTraceProductValue_bound {k d N : ℕ} {ι : Type*} (P : Pencil k d)
    (S : ι → SingleResolventTraceData d) (l : List ι) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (M B : ℝ) (hM : 1≤M) (hBnonneg : 0≤B) (hN : 0<N)
    (hB : ∀ i,‖(S i).scale‖*(∑ a,∑ b,‖(S i).B a b‖)≤B)
    (hshift : ∀ i,‖(S i).shift‖≤B)
    (hG : ∀ s i j,‖((P.evaluate (S s).z X)⁻¹) i j‖≤M) :
    ‖singleTraceProductValue P (l.map S) X‖≤(2*B*M)^l.length := by
  induction l with
  | nil => simp [singleTraceProductValue]
  | cons i l ih =>
    have hi := (S i).matrixValue_bound P X M B (zero_le_one.trans hM) hN (hB i) (hshift i) (hG i)
    have hb : B*M+B≤2*B*M := by nlinarith
    apply (norm_mul_le _ _).trans
    exact (mul_le_mul (hi.trans hb) ih (norm_nonneg _) (by positivity)).trans_eq (by
      simp only [List.length_cons,pow_succ]; ring)

theorem singleTraceProductValue_uniform_growth {k d : ℕ} {ι : Type*} (P : Pencil k d)
    (S : ℕ → ι → SingleResolventTraceData d) (l : List ι)
    (C B : ℝ) (r : ℕ) (hBnonneg : 0≤B)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (hG : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r) :
    ∀ N,0<N →∀ z : EntryIndex k N → ℂ,
      ‖singleTraceProductValue P (l.map (S N)) (hermitianMatricesFromEntries z)‖≤
        (2*B*max 1 C)^l.length*((N:ℝ)*entryNormEnvelope z)^(r*l.length) := by
  intro N hN z
  let R := (N:ℝ)*entryNormEnvelope z
  have hR : 1≤R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (entryNormEnvelope_one_le z)
  have hM : 1≤max 1 C*R^r := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR)
  have hb := singleTraceProductValue_bound P (S N) l (hermitianMatricesFromEntries z)
    (max 1 C*R^r) B hM hBnonneg hN (hB N) (hshift N)
    (fun s i j=>(hG N hN z s i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  exact hb.trans_eq (by dsimp [R]; rw [←mul_assoc,mul_pow,←pow_mul])

end PolynomialWigner
