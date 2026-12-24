import PolynomialWigner.VariableUniformTwoResolventLaw
import PolynomialWigner.MesoscopicFourSigns

/-! The signed regular traces used in microscopic overlap estimates follow
from the proved two-resolvent law for the original one-resolvent events. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1600000

/-- The reflected inverse is the adjoint inverse for an actual Hermitian
input tuple. This uses the self-adjoint pencil coefficients. -/
theorem Pencil.inverse_reflection {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (z : ℂ) :
    (P.evaluate (star z) X)⁻¹=((P.evaluate z X)⁻¹).conjTranspose := by
  rw [Matrix.conjTranspose_nonsing_inv]
  congr 1
  ext ⟨a,i⟩ ⟨b,j⟩
  have hK₀ := congrArg (fun T=>T a b) P.hermitian₀
  have hK (r : Fin k) := congrArg (fun T=>T a b) (P.hermitian r)
  have hX' (r : Fin k) := congrArg (fun T=>T i j) (hX r)
  simp only [Matrix.conjTranspose_apply] at hK₀ hK hX'
  simp only [Pencil.evaluate,Pencil.constant,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.conjTranspose_apply,star_sub,star_mul,star_sum,star_star,smul_eq_mul,hK₀,hK,hX']
  by_cases hij : i=j <;> by_cases hab : a=0 ∧ b=0 <;>
    simp [distinguished,hij,Ne.symm,hab,and_comm,mul_comm]

theorem fullPhysicalLift_eq_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m m ℂ) :
    fullPhysicalLift (n:=n) B=Matrix.kronecker B 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [fullPhysicalLift_apply]
  change (if i=j then B a b else 0)=B a b*(if i=j then (1:ℂ) else 0)
  split_ifs <;> simp

/-- A full four-sign trace is one coordinate of the finite canonical energy. -/
theorem signedTwoTrace_le_canonical_energy {k d N : ℕ} (P : Pencil k d)
    (b : BoundaryData d) (E η : ℝ) (hη : 0<η) (hN : 0<N)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (a c : Fin (d+1)) (st : Bool×Bool) :
    ‖signedTwoTrace (P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹
      (Matrix.kronecker (regularCoordinate b.P 0 a c) (1:Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ)≤
      regularTraceSize (fun j=>(canonicalRegularFinFamily b E η hη j).matrixValue P X) := by
  let i : CanonicalRegularIndex d := ((!st.1,!st.2),(((a,c),false),((a,c),false)))
  have hv := norm_le_regularTraceSize
    (fun v=>(canonicalRegularFamily b E η hη v).matrixValue P X) i
  have hb := (canonicalRegularFamily b E η hη i).full_trace_bound P X hN _ hv
  have hrefl : (P.evaluate ((E:ℂ)+((-η:ℝ):ℂ)*Complex.I) X)⁻¹=
      ((P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹).conjTranspose := by
    convert P.inverse_reflection X hX ((E:ℂ)+(η:ℂ)*Complex.I) using 2; simp
  have he (s : Bool) : (P.evaluate (schurSignedParameter E η (!s)) X)⁻¹=
      if s then (P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹
      else ((P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹).conjTranspose := by
    cases s
    · simpa only [Bool.not_false,Bool.false_eq_true,ite_false,schurSignedParameter,ite_true] using hrefl
    · simp [schurSignedParameter]
  change ‖Matrix.trace ((P.evaluate (schurSignedParameter E η (!st.1)) X)⁻¹*
    fullPhysicalLift (regularCoordinate b.P 0 a c)*
    (P.evaluate (schurSignedParameter E η (!st.2)) X)⁻¹*
    fullPhysicalLift (regularCoordinate b.P 0 a c).conjTranspose)‖≤_ at hb
  rw [he,he,←fullPhysicalLift_conjTranspose,fullPhysicalLift_eq_kronecker] at hb
  rw [canonicalRegularFinFamily_energy]
  exact (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)).mpr (by
    simpa only [signedTwoTrace,mul_comm (N:ℝ)] using hb)

/-- The mesoscopic reference height, with a harmless positive value at N=0. -/
def mesoscopicTraceHeight (N : ℕ) : ℝ := if N=0 then 1 else (N:ℝ)^(-(2/3:ℝ))

theorem mesoscopicTraceHeight_pos (N : ℕ) : 0<mesoscopicTraceHeight N := by
  unfold mesoscopicTraceHeight
  split_ifs with h
  · norm_num
  · exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _

theorem mesoscopicTraceHeight_eq {N : ℕ} (hN : 0<N) :
    mesoscopicTraceHeight N=(N:ℝ)^(-(2/3:ℝ)) := if_neg (Nat.ne_of_gt hN)

theorem mesoscopicTraceHeight_le_one {N : ℕ} (hN : 0<N) : mesoscopicTraceHeight N≤1 := by
  rw [mesoscopicTraceHeight_eq hN]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

theorem mesoscopicTraceHeight_tendsto : Tendsto mesoscopicTraceHeight atTop (𝓝 0) := by
  apply Tendsto.congr' _ ((tendsto_rpow_neg_atTop (show (0:ℝ)<2/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop))
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (mesoscopicTraceHeight_eq hN).symm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The signed regular trace premise of the microscopic decomposition is a
consequence of the actual one-resolvent event and the proved moment law. -/
theorem MinimalDeterministicData.signed_regular_traces_of_ordinary_events {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : MinimalDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (M : ℝ) (hM : 0≤M) (hSchur : PolynomialSchurControl P)
    (hO : ∀ρ : ℝ,0<ρ → Nonempty
      (OrdinaryResolventEstimateEvent W P D E mesoscopicTraceHeight M ρ)) :
    ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        ((P.evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1:Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1) := by
  obtain ⟨c₀,hc₀,hZ⟩ := A.regularTraceSize_stochasticallyDominated_variable_cutoff W E b hR M hM hSchur
  have hsmall : ∀ᶠ N in atTop,mesoscopicTraceHeight N≤c₀ :=
    mesoscopicTraceHeight_tendsto.eventually (eventually_le_nhds hc₀)
  have hh := hZ mesoscopicTraceHeight mesoscopicTraceHeight_pos
    (fun _ hN=>mesoscopicTraceHeight_le_one hN)
    (fun _ hN=>(mesoscopicTraceHeight_eq hN).ge) hsmall hO
  intro a c st
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)),
    abs_of_nonneg (zero_le_one.trans (one_le_regularTraceSize _))]
  have he : (-(2:ℝ)/3)=-(2/3:ℝ) := by ring
  rw [he,←mesoscopicTraceHeight_eq hN]
  exact signedTwoTrace_le_canonical_energy P b E _ (mesoscopicTraceHeight_pos N) hN
    (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) a c st

end PolynomialWigner
