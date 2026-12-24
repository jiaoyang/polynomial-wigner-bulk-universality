import PolynomialWigner.SingleProductInteraction
import PolynomialWigner.PhysicalLiftL2

/-! Transpose symmetry of the actual real-class interaction observable.
The spectral parameter may be complex: transpose, unlike adjoint, leaves it
unchanged. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1000000

 theorem matrix_transpose_eq_self_of_hermitian_real {ι : Type*}
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose=A) (hr : ∀i j,star (A i j)=A i j) :
    A.transpose=A := by
  ext i j
  simpa only [Matrix.conjTranspose_apply,hr,Matrix.transpose_apply] using congrArg (fun M=>M i j) hA

 theorem distinguished_transpose (d : ℕ) : (distinguished d).transpose=distinguished d := by
  ext i j
  simp only [distinguished,Matrix.transpose_apply,and_comm]

 theorem fullPhysicalLift_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) :
    (fullPhysicalLift (n:=n) A).transpose=fullPhysicalLift A.transpose := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.transpose_apply,fullPhysicalLift_apply,eq_comm]

 theorem physicalTraceMatrix_transpose_of_symmetric {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (K : Matrix m m ℂ) (T : Matrix (m×n) (m×n) ℂ)
    (hK : K.transpose=K) (hT : T.transpose=T) :
    (physicalTraceMatrix (Matrix.traceLinearMap m ℂ ℂ) K (physicalBlocks T)).transpose=
      physicalTraceMatrix (Matrix.traceLinearMap m ℂ ℂ) K (physicalBlocks T) := by
  have hb (i j : n) : (physicalBlocks T j i).transpose=physicalBlocks T i j := by
    ext a b
    exact congrArg (fun M=>M (a,i) (b,j)) hT
  ext i j
  change Matrix.trace (K*physicalBlocks T j i)=Matrix.trace (K*physicalBlocks T i j)
  rw [←Matrix.trace_transpose (K*physicalBlocks T j i),Matrix.transpose_mul,hK,hb,Matrix.trace_mul_comm]

namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)
 theorem evaluate_transpose (hK₀ : P.K₀.transpose=P.K₀) (hK : ∀r,(P.K r).transpose=P.K r)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).transpose=X r) (z : ℂ) :
    (P.evaluate z X).transpose=P.evaluate z X := by
  have hc : (P.constant z).transpose=P.constant z := by
    simp only [Pencil.constant,Matrix.transpose_sub,Matrix.transpose_smul,hK₀,distinguished_transpose]
  ext ⟨a,i⟩ ⟨b,j⟩
  change P.constant z b a*(if j=i then 1 else 0)-(∑r,P.K r b a*X r j i)=
    P.constant z a b*(if i=j then 1 else 0)-(∑r,P.K r a b*X r i j)
  have hce := congrArg (fun M=>M a b) hc
  have hke (r : Fin k) := congrArg (fun M=>M a b) (hK r)
  have hxe (r : Fin k) := congrArg (fun M=>M i j) (hX r)
  simp only [Matrix.transpose_apply] at hce hke hxe
  simp only [hce,hke,hxe,eq_comm]

 theorem internalTraceMatrix_projected_resolvent_transpose
    (hK₀ : P.K₀.transpose=P.K₀) (hK : ∀r,(P.K r).transpose=P.K r)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).transpose=X r) (z : ℂ) (r : Fin k) :
    (P.internalTraceMatrix r (P.physicalResolvent z X*physicalLift (distinguished d)*P.physicalResolvent z X)).transpose=
      P.internalTraceMatrix r (P.physicalResolvent z X*physicalLift (distinguished d)*P.physicalResolvent z X) := by
  have hG : ((P.evaluate z X)⁻¹).transpose=(P.evaluate z X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,P.evaluate_transpose hK₀ hK X hX z]
  have hT : (((P.evaluate z X)⁻¹*fullPhysicalLift (n:=Fin N) (distinguished d)*(P.evaluate z X)⁻¹)).transpose=
      (P.evaluate z X)⁻¹*fullPhysicalLift (distinguished d)*(P.evaluate z X)⁻¹ := by
    simp only [Matrix.transpose_mul,hG,fullPhysicalLift_transpose,distinguished_transpose,Matrix.mul_assoc]
  have hh := physicalTraceMatrix_transpose_of_symmetric (P.K r) _ (hK r) hT
  simpa only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,Pencil.physicalResolvent,Pencil.internalTraceMatrix] using hh
end Pencil

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : WignerInput k β Ω μ)
 theorem internalTraceMatrix_projected_resolvent_transpose_real {d N : ℕ}
    (P : Pencil k d) (hβ : β=.one)
    (hK₀ : ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : ∀r i j,star (P.K r i j)=P.K r i j) (z : ℂ) (ω : Ω) (r : Fin k) :
    (P.internalTraceMatrix r (P.physicalResolvent z (fun r=>W.X N r ω)*physicalLift (distinguished d)*
      P.physicalResolvent z (fun r=>W.X N r ω))).transpose=
      P.internalTraceMatrix r (P.physicalResolvent z (fun r=>W.X N r ω)*physicalLift (distinguished d)*
        P.physicalResolvent z (fun r=>W.X N r ω)) := by
  apply P.internalTraceMatrix_projected_resolvent_transpose
  · exact matrix_transpose_eq_self_of_hermitian_real P.K₀ P.hermitian₀ hK₀
  · intro s; exact matrix_transpose_eq_self_of_hermitian_real (P.K s) (P.hermitian s) (hK s)
  · intro s
    exact matrix_transpose_eq_self_of_hermitian_real _ (W.hermitian N s ω)
      (fun i j=>Complex.conj_eq_iff_im.mpr (W.real_entries hβ N s ω i j))
 theorem singleTraceProductDerivative_interaction_actual {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (hK₀ : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (ζ σ : ℂ) (S : Fin n → SingleResolventTraceData d)
    (hB : ∀j,(S j).B=distinguished d) (hscale : ∀j,(S j).scale=σ⁻¹) (ω : Ω) :
    (∑v : EntryIndex k N × Bool,W.entryCoordinateVariance N v*
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
        P.physicalResolvent ζ (fun r=>W.X N r ω))*
      singleTraceProductDerivative P p hP (List.ofFn S) v (W.entryTuple N ω))=
    ∑j,(P.scalarInteraction β σ (P.physicalResolvent ζ (fun r=>W.X N r ω))
        (P.physicalResolvent (S j).z (fun r=>W.X N r ω))+
      W.scalarInteractionDiagonalCorrection P σ (P.physicalResolvent ζ (fun r=>W.X N r ω))
        (P.physicalResolvent (S j).z (fun r=>W.X N r ω)))*
      excludedProduct (fun i=>(S i).matrixValue P (fun r=>W.X N r ω)) j := by
  have hh := W.singleTraceProductDerivative_interaction P p hP hN ζ σ S hB hscale (W.entryTuple N ω)
    (fun hβ j r=>by
      rw [W.hermitianMatricesFromEntries_entryTuple]
      exact W.internalTraceMatrix_projected_resolvent_transpose_real P hβ (hK₀ hβ) (hK hβ) (S j).z ω r)
  simpa only [W.hermitianMatricesFromEntries_entryTuple] using hh

end WignerInput
end PolynomialWigner
