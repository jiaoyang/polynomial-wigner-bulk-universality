import PolynomialWigner.SingleProductCalculus
import PolynomialWigner.MicroscopicProductJets
import PolynomialWigner.ScalarInteractionCovariance
import PolynomialWigner.NonregularResolventCoordinate

/-! The true first derivative of the centered trace product yields exactly
the interaction terms of the scalar loop hierarchy, including repeated
spectral parameters and arbitrary affine shifts. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000

 theorem BivariateSmoothJet.first_finite_product {n : ℕ}
    (J : BivariateSmoothJet) (F : Fin n → BivariateSmoothJet)
    (hJ : ∀x y,J.value (0,0) x y=∏i,(F i).value (0,0) x y)
    (b : Bool) (x y : ℝ) :
    J.value (if b then (0,1) else (1,0)) x y=
      ∑i,(F i).value (if b then (0,1) else (1,0)) x y*
        excludedProduct (fun j=>(F j).value (0,0) x y) i := by
  cases b with
  | false =>
    have hj := J.deriv_x (0,0) x y
    have hp := HasDerivAt.finset_prod (u:=Finset.univ) (fun i _=>(F i).deriv_x (0,0) x y)
    simp only [hJ] at hj
    simpa only [Bool.false_eq_true,↓reduceIte,zero_add,Finset.mem_univ,excludedProduct,smul_eq_mul,mul_comm]
      using hj.unique hp
  | true =>
    have hj := J.deriv_y (0,0) x y
    have hp := HasDerivAt.finset_prod (u:=Finset.univ) (fun i _=>(F i).deriv_y (0,0) x y)
    simp only [hJ] at hj
    simpa only [↓reduceIte,zero_add,Finset.mem_univ,excludedProduct,smul_eq_mul,mul_comm]
      using hj.unique hp

namespace SingleResolventTraceData
variable {k d N : ℕ} (S : SingleResolventTraceData d) (P : Pencil k d)
 theorem jet_first (p : NCPolynomial k) (hP : P.Realizes p)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (b : Bool) (x : ℂ) :
    (S.jet P p hP a y).value (if b then (0,1) else (1,0)) x.re x.im=
      S.scale*physicalScalarTrace (N:ℂ)⁻¹
        (physicalEntryDirection P.K a b*
          (P.physicalResolvent S.z (hermitianMatricesFromEntries (replaceEntry a x y))*physicalLift S.B*
            P.physicalResolvent S.z (hermitianMatricesFromEntries (replaceEntry a x y)))) := by
  rw [S.jet_eq_affine]
  have hq : (if b then (0,1) else (1,0))≠((0,0):ℕ×ℕ) := by cases b <;> decide
  simp only [BivariateSmoothJet.affine,if_neg hq,add_zero]
  rw [P.hermitianSingleResolventJet_first,projectedPhysicalTrace_apply]
  simp only [map_mul,P.physicalBlocks_actualHermitianDirections]
  congr 1
  rw [←physicalBlockMean_physicalLift_mul,physicalScalarTrace_apply]
  let G := P.physicalResolvent S.z (hermitianMatricesFromEntries (replaceEntry a x y))
  change Matrix.trace (physicalBlockMean (N:ℂ)⁻¹ (physicalLift S.B*(G*physicalEntryDirection P.K a b*G)))=_
  calc
    _=Matrix.trace (physicalBlockMean (N:ℂ)⁻¹ ((physicalLift S.B*G)*(physicalEntryDirection P.K a b*G))) := by simp only [Matrix.mul_assoc]
    _=Matrix.trace (physicalBlockMean (N:ℂ)⁻¹ ((physicalEntryDirection P.K a b*G)*(physicalLift S.B*G))) :=
      trace_physicalBlockMean_mul_comm _ _ _
    _=_ := by simp only [G,Matrix.mul_assoc]
end SingleResolventTraceData

 theorem singleTraceProductDerivative_ofFn {k d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (S : Fin n → SingleResolventTraceData d) (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    singleTraceProductDerivative P p hP (List.ofFn S) v z=
      ∑j,(S j).scale*physicalScalarTrace (N:ℂ)⁻¹
        (physicalEntryDirection P.K v.1 v.2*
          (P.physicalResolvent (S j).z (hermitianMatricesFromEntries z)*physicalLift (S j).B*
            P.physicalResolvent (S j).z (hermitianMatricesFromEntries z)))*
        excludedProduct (fun i=>(S i).matrixValue P (hermitianMatricesFromEntries z)) j := by
  have he : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1=>z j)=z :=
    replaceEntry_original (fun j z=>z j) v.1 z
  unfold singleTraceProductDerivative entryJetObservable
  rw [BivariateSmoothJet.first_finite_product
    (singleTraceProductJet P p hP (List.ofFn S) v.1 (fun j=>z j))
    (fun j=>(S j).jet P p hP v.1 (fun j=>z j))]
  · simp only [SingleResolventTraceData.jet_first,SingleResolventTraceData.jet_value,he]
  · intro x y
    simp only [singleTraceProductJet,SmoothTestExpression.smoothJet_value_zero,
      SmoothTestExpression.eval_product,List.map_map,List.map_ofFn,List.prod_ofFn,Function.comp_def,
      SmoothTestExpression.eval]

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : WignerInput k β Ω μ)

 theorem singleTraceProductDerivative_interaction {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (ζ σ : ℂ) (S : Fin n → SingleResolventTraceData d)
    (hB : ∀j,(S j).B=distinguished d) (hscale : ∀j,(S j).scale=σ⁻¹)
    (z : EntryIndex k N → ℂ)
    (hsym : β=.one → ∀j r,
      (P.internalTraceMatrix r
        (P.physicalResolvent (S j).z (hermitianMatricesFromEntries z)*physicalLift (distinguished d)*
          P.physicalResolvent (S j).z (hermitianMatricesFromEntries z))).transpose=
      P.internalTraceMatrix r
        (P.physicalResolvent (S j).z (hermitianMatricesFromEntries z)*physicalLift (distinguished d)*
          P.physicalResolvent (S j).z (hermitianMatricesFromEntries z))) :
    (∑v : EntryIndex k N × Bool,W.entryCoordinateVariance N v*
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
        P.physicalResolvent ζ (hermitianMatricesFromEntries z))*
      singleTraceProductDerivative P p hP (List.ofFn S) v z)=
    ∑j,(P.scalarInteraction β σ (P.physicalResolvent ζ (hermitianMatricesFromEntries z))
        (P.physicalResolvent (S j).z (hermitianMatricesFromEntries z))+
      W.scalarInteractionDiagonalCorrection P σ (P.physicalResolvent ζ (hermitianMatricesFromEntries z))
        (P.physicalResolvent (S j).z (hermitianMatricesFromEntries z)))*
      excludedProduct (fun i=>(S i).matrixValue P (hermitianMatricesFromEntries z)) j := by
  simp_rw [singleTraceProductDerivative_ofFn,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←W.scalar_interaction_covariance P hN σ
    (P.physicalResolvent ζ (hermitianMatricesFromEntries z))
    (P.physicalResolvent (S j).z (hermitianMatricesFromEntries z)) (fun h r=>hsym h j r)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [hB,hscale]
  ring

end WignerInput
end PolynomialWigner
