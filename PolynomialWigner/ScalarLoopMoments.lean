import PolynomialWigner.ScalarLoopGrowth

/-! Measurability and true polynomial second moments of the actual corrected
scalar loop expression. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 300000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem continuous_correctedScalarLoopExpression {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (ζ σ : ℂ) (hζ : ζ.im≠0)
    (S : Fin n → SingleResolventTraceData d) :
    Continuous (fun z : EntryIndex k N → ℂ=>
      W.correctedScalarLoopExpression P ζ σ S (hermitianMatricesFromEntries z)) := by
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
  have hmean : Continuous (fun z=>physicalBlockMean (N:ℂ)⁻¹ (G z)) :=
    hG.matrix_trace.const_smul _
  have hvar : Continuous (fun z=>varianceMap P.K (physicalBlockMean (N:ℂ)⁻¹ (G z))) := by
    change Continuous (fun z=>∑ r,P.K r*physicalBlockMean (N:ℂ)⁻¹ (G z)*P.K r)
    exact continuous_finset_sum _ (fun r _=>(continuous_const.matrix_mul hmean).matrix_mul continuous_const)
  have hQ : Continuous (fun z=>quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K)
      (physicalBlockMean (N:ℂ)⁻¹ (G z))) :=
    (continuous_const.sub (continuous_const.matrix_mul hmean).matrix_trace).add (hvar.matrix_mul hmean).matrix_trace
  have hτ (A : (EntryIndex k N → ℂ) → Matrix (Fin N) (Fin N) (InternalMatrix d))
      (ha : Continuous A) : Continuous (fun z=>physicalScalarTrace (N:ℂ)⁻¹ (A z)) :=
    (ha.matrix_trace.const_smul (N:ℂ)⁻¹).matrix_trace
  have hT : Continuous (fun z=>P.scalarTransposeContraction (G z)) := by
    apply continuous_const.mul
    apply continuous_finset_sum
    intro r _
    exact hτ _ (((continuous_const.matrix_mul hG.matrix_transpose).matrix_mul continuous_const).matrix_mul hG)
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
  have hI (j : Fin n) : Continuous (fun z=>P.scalarInteraction β σ (G z) (H j z)) := by
    apply continuous_const.mul
    exact continuous_finset_sum _ (fun r _=>((hint G hG r).matrix_mul (hint _ (hHJH j) r)).matrix_trace)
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
  have hbase : Continuous (fun z=>scalarLoopExpression β
      (quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ (G z)))
      (P.scalarTransposeContraction (G z)) (fun j=>P.scalarInteraction β σ (G z) (H j z)) (fun j=>sv j z)) :=
    ((hQ.add (continuous_const.mul hT)).mul (hprod Finset.univ)).add
      (continuous_finset_sum _ (fun j _=>(hI j).mul (hprod (Finset.univ.erase j))))
  exact hbase.add ((hDQ.mul (hprod Finset.univ)).add
    (continuous_finset_sum _ (fun j _=>(hDI j).mul (hprod (Finset.univ.erase j)))))

/-- Uniform rough second moments for the actual corrected scalar loop.
Only entry growth of the genuine generalized inverses is required; the
Wigner moment assumptions give integrability and the polynomial bound. -/
theorem correctedScalarLoopExpression_second_moment [IsProbabilityMeasure μ] {d n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (σ : ℂ) (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0)
    (S : ℕ → Fin n → SingleResolventTraceData d)
    (C Z B : ℝ) (r : ℕ) (hZ : 0≤Z) (hBnonneg : 0≤B)
    (hζbound : ∀ N,‖ζ N‖≤Z)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (hζrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (hrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r) :
    ∃ A : ℝ,0≤A ∧ ∃ t : ℕ,∀ N,0<N →
      Measurable (fun ω=>W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω)) ∧
      Integrable (fun ω=>‖W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω)‖^2) μ ∧
      (∫ω,‖W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω)‖^2 ∂μ)≤A*(N:ℝ)^t := by
  obtain ⟨A,hA,t,hgrowth⟩ := W.correctedScalarLoopExpression_uniform_growth P σ ζ S C Z B r
    hZ hBnonneg hζbound hB hshift hζrough hrough
  have hmeas (N : ℕ) := (W.continuous_correctedScalarLoopExpression (N:=N) P p hP (ζ N) σ (hζ N) (S N)).measurable
  have hm := W.tuple_observable_second_moment
    (fun (N : ℕ) (z : EntryIndex k N → ℂ)=>W.correctedScalarLoopExpression P (ζ N) σ (S N) (hermitianMatricesFromEntries z)) hmeas A t hA hgrowth
  refine ⟨A^2*(((k:ℝ)+1)^(2*t)*(1+(k:ℝ)*W.entryMomentConstant (2*t))),?_,2*(3*t+1),?_⟩
  · have he := W.entryMomentConstant_nonneg (2*t)
    positivity
  · intro N hN
    constructor
    · simpa only [Function.comp_def,W.hermitianMatricesFromEntries_entryTuple] using
        (hmeas N).comp (W.measurable_entryTuple N)
    · simpa only [Function.comp_def,W.hermitianMatricesFromEntries_entryTuple] using hm N hN

end WignerInput
end PolynomialWigner
