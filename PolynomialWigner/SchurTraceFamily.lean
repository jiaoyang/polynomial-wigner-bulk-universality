import PolynomialWigner.SchurRegularWordBounds
import PolynomialWigner.ActualTraceSizeMoments

/-! The four positive-trace controls are actual coordinates of one finite
trace family, so the same random trace size controls all Schur word bounds. -/
noncomputable section
namespace PolynomialWigner
set_option maxHeartbeats 1600000
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace TwoResolventTraceData
variable {k d N : ℕ}

theorem full_trace_eq_nat_mul (T : TwoResolventTraceData d) (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hN : 0<N) :
    Matrix.trace ((P.evaluate T.zs X)⁻¹*fullPhysicalLift T.Ba*(P.evaluate T.zt X)⁻¹*
      fullPhysicalLift T.Bb)=(N:ℂ)*T.matrixValue P X := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [T.matrixValue_full P,projectedPhysicalTrace_eq_full_trace]
  change _=(N:ℂ)*((N:ℂ)⁻¹*Matrix.trace
    (fullPhysicalLift T.Bb*((P.evaluate T.zs X)⁻¹*fullPhysicalLift T.Ba*(P.evaluate T.zt X)⁻¹)))
  rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul,Matrix.trace_mul_comm]

 theorem full_trace_bound (T : TwoResolventTraceData d) (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hN : 0<N) (Z : ℝ)
    (hZ : ‖T.matrixValue P X‖≤Z) :
    ‖Matrix.trace ((P.evaluate T.zs X)⁻¹*fullPhysicalLift T.Ba*(P.evaluate T.zt X)⁻¹*
      fullPhysicalLift T.Bb)‖≤(N:ℝ)*Z := by
  rw [T.full_trace_eq_nat_mul P X hN,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)
end TwoResolventTraceData

def schurSignedParameter (E η : ℝ) (s : Bool) : ℂ :=
  (E:ℂ)+((if s then -η else η):ℝ)*Complex.I

 theorem schurSignedParameter_im_ne (E η : ℝ) (hη : 0<η) (s : Bool) :
    (schurSignedParameter E η s).im≠0 := by
  cases s <;> simp [schurSignedParameter,hη.ne']

/-- All signs and all pairs from a fixed internal family. -/
def schurTraceFamily {d : ℕ} {ι : Type*} (B : ι → InternalMatrix d)
    (E η : ℝ) (hη : 0<η) (v : (Bool × Bool) × (ι × ι)) : TwoResolventTraceData d where
  zs := schurSignedParameter E η v.1.1
  zt := schurSignedParameter E η v.1.2
  hs := schurSignedParameter_im_ne E η hη v.1.1
  ht := schurSignedParameter_im_ne E η hη v.1.2
  Ba := B v.2.1
  Bb := (B v.2.2).conjTranspose

/-- The actual diagonal pair coordinates give all four traces used in the
central HS identity, with no extra normalization constant. -/
theorem schurTraceFamily_four_trace_bound {k d N : ℕ} {ι : Type*} [Fintype ι]
    (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hN : 0<N)
    (B : ι → InternalMatrix d) (E η : ℝ) (hη : 0<η) (i : ι) (s t : Bool) :
    ‖Matrix.trace ((P.evaluate (schurSignedParameter E η s) X)⁻¹*fullPhysicalLift (B i)*
      (P.evaluate (schurSignedParameter E η t) X)⁻¹*(fullPhysicalLift (n:=Fin N) (B i)).conjTranspose)‖≤
      (N:ℝ)*regularTraceSize (fun v=> (schurTraceFamily B E η hη v).matrixValue P X) := by
  rw [fullPhysicalLift_conjTranspose]
  have hb := norm_le_regularTraceSize
    (fun v : (Bool × Bool) × (ι × ι) => (schurTraceFamily B E η hη v).matrixValue P X) ((s,t),(i,i))
  have he := (schurTraceFamily B E η hη ((s,t),(i,i))).full_trace_bound P X hN _ hb
  simpa only [schurTraceFamily] using he

/-- A larger finite family may contain additional projected coordinates;
the same bound then follows from inclusion of the four-sign coordinates. -/
theorem finiteFamily_four_trace_bound {k d N : ℕ} {ι ν : Type*} [Fintype ν]
    (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hN : 0<N)
    (B : ι → InternalMatrix d) (E η : ℝ) (hη : 0<η) (F : ν → TwoResolventTraceData d)
    (hF : ∀ v,∃ j,F j=schurTraceFamily B E η hη v) (i : ι) (s t : Bool) :
    ‖Matrix.trace ((P.evaluate (schurSignedParameter E η s) X)⁻¹*fullPhysicalLift (B i)*
      (P.evaluate (schurSignedParameter E η t) X)⁻¹*(fullPhysicalLift (n:=Fin N) (B i)).conjTranspose)‖≤
      (N:ℝ)*regularTraceSize (fun j=>(F j).matrixValue P X) := by
  obtain ⟨j,hj⟩ := hF ((s,t),(i,i))
  rw [fullPhysicalLift_conjTranspose]
  have hb := norm_le_regularTraceSize (fun j=>(F j).matrixValue P X) j
  rw [hj] at hb
  have he := (schurTraceFamily B E η hη ((s,t),(i,i))).full_trace_bound P X hN _ hb
  simpa only [schurTraceFamily] using he

end PolynomialWigner
