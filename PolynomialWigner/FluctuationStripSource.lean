import PolynomialWigner.FluctuationSourceTails
import PolynomialWigner.UniformCenteredFactorMoments

/-! The averaged conditional-inverse source has the optimal local-law scale
on the regular spectral strip. The actual minor law and polynomial envelope
supply all factor moments, so no fluctuation-averaging premise remains. -/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance fluctuationStripMatrixMeasurable {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))
local instance fluctuationStripMatrixBorel {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))
set_option maxHeartbeats 1000000

 theorem fluctuation_scale_geometry {n η : ℝ} (hn : 0<n)
    (hη : 0<η) (hl : n⁻¹≤η) (hu : η≤1) :
    let ψ := 1/(Real.sqrt n*Real.sqrt η)
    0<ψ ∧ ψ≤1 ∧ 1≤n*ψ^2 ∧ ψ^2=1/(n*η) := by
  dsimp only
  have hd : 0<Real.sqrt n*Real.sqrt η := mul_pos (Real.sqrt_pos.mpr hn) (Real.sqrt_pos.mpr hη)
  have hsq : (Real.sqrt n*Real.sqrt η)^2=n*η := by
    rw [mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hη.le]
  have hnη : 1≤n*η := by
    have hh := mul_le_mul_of_nonneg_left hl hn.le
    rw [mul_inv_cancel₀ hn.ne'] at hh
    exact hh
  have hden : 1≤Real.sqrt n*Real.sqrt η := by nlinarith
  have he : (1/(Real.sqrt n*Real.sqrt η))^2=1/(n*η) := by rw [div_pow,one_pow,hsq]
  refine ⟨one_div_pos.mpr hd,(div_le_one hd).mpr hden,?_,he⟩
  rw [he]
  have hh : n*(1/(n*η))=1/η := by field_simp
  rw [hh]
  exact (le_div_iff₀ hη).mpr (by simpa using hu)

namespace WignerInput
open FluctuationWord
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem averaged_centered_inverse_strip_tail
    (P : Pencil k d) (D : DysonData P) {p : NCPolynomial k} (hP : P.Realizes p)
    (E δ Q : ℝ) (hQ : 0≤Q) (hLaw : FiniteMinorOrdinaryLaw W P D E δ Q)
    (hQz : ∀z : ℂ,|z.re-E|≤δ→0 < |z.im|→|z.im|≤1→‖(D.M z)⁻¹‖≤Q)
    (φ : InternalMatrix d →+ ℂ) (hφm : Measurable φ)
    (K : ℝ) (hK : 0≤K) (hφ : ∀A,‖φ A‖≤K*‖A‖)
    (A : ℝ) (hA : 0≤A) (m : ℕ)
    (hAtom : ∀N : ℕ,∀z : ℂ,|z.re-E|≤δ→((N+1:ℕ):ℝ)⁻¹≤|z.im|→|z.im|≤1→
      ∀x b,‖coordinateAtom P z b x‖≤A*scaledEntryEnvelope (N+1) x^m)
    {γ ε s : ℝ} (hγ : 0<γ) (hγone : γ≤1) (hε : 0<ε) (hs : 0<s) :
    ∀ᶠN : ℕ in atTop,∀z : ℂ,|z.re-E|≤δ→((N+1:ℕ):ℝ)^(γ-1)≤|z.im|→|z.im|≤1→
      μ {ω | ((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*|z.im|)<
        ‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z φ (W.entryTuple (N+1) ω)‖}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
  let ι := fun N : ℕ=>{z : ℂ // |z.re-E|≤δ ∧ ((N+1:ℕ):ℝ)^(γ-1)≤|z.im| ∧ |z.im|≤1}
  let z : ∀N,ι N→ℂ := fun _ j=>j.val
  let ψ : ∀N,ι N→ℝ := fun N j=>1/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt |j.val.im|)
  have him (N) (j : ι N) : ((N+1:ℕ):ℝ)⁻¹≤|j.val.im| := by
    have hh := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N) : (1:ℝ)≤(N+1:ℕ))
      (show (-1:ℝ)≤γ-1 by linarith)
    simpa only [Real.rpow_neg_one] using hh.trans j.property.2.1
  have hjpos (N) (j : ι N) : 0 < |j.val.im| :=
    (inv_pos.mpr (by positivity : (0:ℝ)<(N+1:ℕ))).trans_le (him N j)
  have hgeom (N) (j : ι N) := fluctuation_scale_geometry
    (by positivity : (0:ℝ)<(N+1:ℕ)) (hjpos N j) (him N j) j.property.2.2
  have ht := W.averaged_centered_inverse_uniform_tail P hP z (fun _ _=>φ) (fun _ _=>hφm) ψ
    (Eventually.of_forall (fun N j=>⟨abs_pos.mp (hjpos N j),(hgeom N j).1,
      (hgeom N j).2.1,by simpa only [ψ,Nat.cast_add,Nat.cast_one] using (hgeom N j).2.2.1⟩))
    (Eventually.of_forall (fun N j f _=>rawFactor_allNormMoments_of_growth W P j.val φ hφm
      K A hK hA hφ m (hAtom N j.val j.property.1 (him N j) j.property.2.2) f))
    (by
      intro q hq
      have hh := uniform_centeredFactor_moments W P D hP E δ Q hQ hLaw hQz φ hφm K hK hφ
        A hA m hAtom (5*(q+q)) (q+q) hγ hγone (by norm_num : (0:ℝ)<1) (q+q) (by omega)
      filter_upwards [hh] with N hN
      intro j U g hU hg hprim hlen
      let v : FactorSpectralIndex E δ γ (5*(q+q)) (q+q) N :=
        {z:=j.val,factor:=g,real_bound:=j.property.1,lower_height:=j.property.2.1,
          upper_height:=j.property.2.2,valid:=fun b hb=>(hg b hb).1,
          deleted_bound:=by
            intro b hb
            have hsub : b.deletedLabels⊆U := by cases b <;> exact (hg _ hb).2.1
            exact (Finset.card_le_card hsub).trans hU,
          length_bound:=hlen,primitive:=hprim}
      simpa only [v,ψ,Real.rpow_one,Nat.cast_add,Nat.cast_one,Nat.mul_comm (q+q) g.degree]
        using hN v) hε hs
  filter_upwards [ht] with N hN
  intro w hre hlow hu
  let j : ι N := ⟨w,hre,hlow,hu⟩
  have he : (ψ N j)^2=1/(((N+1:ℕ):ℝ)*|w.im|) := (hgeom N j).2.2.2
  have hh := hN j
  simpa only [z,j,he,mul_one_div,Nat.cast_add,Nat.cast_one] using hh

end WignerInput
end PolynomialWigner
