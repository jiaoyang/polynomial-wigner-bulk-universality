import PolynomialWigner.OrdinaryBootstrapScales
import PolynomialWigner.ConditionRRectangle
import PolynomialWigner.EntrywiseSpectralDescent

/-! Finite-size ordinary bootstrap for the actual Wigner resolvent. Its
premises are the proved Schur concentration event, the actual coefficient
event, averaged high-height initialization, and explicit scalar inequalities. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem ordinary_rectangle_bootstrap (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E : ℝ) (R : RegularRectangleControl D E)
    (ω : Ω) (t H A r rmean : ℝ) (ht : 0<t) (hH : 1≤H) (htH : t≤H)
    (hA : 0≤A) (hAH : A≤H) (hr : 0≤r) (hr1 : r≤1) (hrmean : 0≤rmean)
    (mgrid ngrid : ℕ) (hmg : 0<mgrid) (hng : 0<ngrid)
    (S : P.SchurRepresentation (fun r=>W.X (N+1) r ω))
    (hSD : L2ActionBound S.D A) (hSV : L2ActionBound S.V A)
    (T : (i : Fin (N+1))→P.SchurRepresentation (inputMinor (fun r=>W.X (N+1) r ω) i))
    (hTD : ∀i,L2ActionBound (T i).D A) (hTV : ∀i,L2ActionBound (T i).V A)
    (hcon : ∀j : Fin (mgrid+1) × Fin (ngrid+1),W.SchurConcentrationAt (N:=N) P
      (spectralGridPoint (E-R.width) (E+R.width) t H mgrid ngrid j) A ω)
    (hmean : ∀i : Fin (mgrid+1),‖P.resolventMean
      ((affineMesh (E-R.width) (E+R.width) mgrid i:ℂ)+(H:ℂ)*Complex.I)
      (fun r=>W.X (N+1) r ω)-D.M
      ((affineMesh (E-R.width) (E+R.width) mgrid i:ℂ)+(H:ℂ)*Complex.I)‖≤rmean)
    (hmeanSmall : (R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖)*rmean≤1/2)
    (hdiagSmall : (d+1:ℝ)^2*R.bound*(‖P.varianceCLM‖*rmean+
      P.highDysonScale ((N+1:ℕ):ℝ) (R.pencilConstant*H) A)≤1/2)
    (hinitSmall : P.highErrorScale ((N+1:ℕ):ℝ) (R.pencilConstant*H) R.bound R.bound A≤r)
    (hInvSmall : (d+1:ℝ)^2*r*(R.inverseConstant*H)≤1/2)
    (hbranchSmall : (R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖)*r≤1/2)
    (hgap : P.branchErrorScale ((N+1:ℕ):ℝ) t R.bound R.bound r (R.inverseConstant*H) A+
      rectangleLipschitzScale ((N+1:ℕ):ℝ) t A R.lipschitz*((H-t)/(ngrid:ℝ))≤r) :
    ∀z∈spectralRectangle (E-R.width) (E+R.width) t H,
      P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)≤
        P.branchErrorScale ((N+1:ℕ):ℝ) t R.bound R.bound r (R.inverseConstant*H) A+
        rectangleLipschitzScale ((N+1:ℕ):ℝ) t A R.lipschitz*
          (2*R.width/(mgrid:ℝ)+(H-t)/(ngrid:ℝ)) := by
  have hposH : 0<H := lt_of_lt_of_le zero_lt_one hH
  have hab : E-R.width≤E+R.width := by linarith [R.width_pos]
  have hSstar : L2ActionBound S.D.conjTranspose A := by rw [S.hermitian_D]; exact hSD
  have hTstar i : L2ActionBound (T i).D.conjTranspose A := by rw [(T i).hermitian_D]; exact hTD i
  have hE0 := P.highDysonScale_nonneg (n:=((N+1:ℕ):ℝ)) (by positivity)
    (mul_nonneg R.pencilConstant_pos.le hposH.le) hA
  have hL0 := P.highLinearScale_nonneg (n:=((N+1:ℕ):ℝ)) hA
  have hinit (i : Fin (mgrid+1)) : P.entrywiseDysonError D
      ((affineMesh (E-R.width) (E+R.width) mgrid i:ℂ)+(H:ℂ)*Complex.I)
      (fun r=>W.X (N+1) r ω)≤r := by
    let x := affineMesh (E-R.width) (E+R.width) mgrid i
    have hz : (x:ℂ)+(H:ℂ)*Complex.I∈spectralRectangle (E-R.width) (E+R.width) t H := by
      simpa only [spectralGridPoint_top] using spectralGridPoint_mem hab htH hmg hng (i,0)
    have hrz := R.regular t H ht hH _ hz
    have hc : W.SchurConcentrationAt (N:=N) P ((x:ℂ)+(H:ℂ)*Complex.I) A ω := by
      simpa only [spectralGridPoint_top] using hcon (i,0)
    obtain ⟨hde,hle⟩ := W.schur_sources_highHeight P hP x H A (R.pencilConstant*H)
      hposH hA hAH ω hrz.2.2.2 hc S hSD hSV T hTD hTV
    exact (W.entrywise_initialization_of_mean_branch P hP D _ (by simpa using hposH.ne') ω
      R.bound R.bound rmean (P.highDysonScale ((N+1:ℕ):ℝ) (R.pencilConstant*H) A)
      (P.highLinearScale ((N+1:ℕ):ℝ) A) R.bound_pos.le R.bound_pos.le hrmean hE0 hL0
      hrz.1 hrz.2.2.1 (hmean i) hdiagSmall hmeanSmall hde hle).trans hinitSmall
  have hG : ∀z∈spectralRectangle (E-R.width) (E+R.width) t H,∀i j,
      ‖P.physicalResolvent z (fun r=>W.X (N+1) r ω) i j‖≤roughRectangleInverseScale t A := by
    intro z hz i j
    have hη := ht.trans_le hz.2.1
    have hg := S.inverse_l2_bound_allHeight z.re z.im A A hη hA hA hSD hSV
    rw [Complex.re_add_im] at hg
    apply physicalBlocks_norm_le_of_action _ _ (by unfold roughRectangleInverseScale; positivity)
      (hg.mono (by positivity) ?_) i j
    unfold roughRectangleInverseScale
    gcongr
    exact hz.2.1
  have hsource (j : Fin (mgrid+1) × Fin (ngrid+1))
      (hb : P.entrywiseDysonError D (spectralGridPoint (E-R.width) (E+R.width) t H mgrid ngrid j)
        (fun r=>W.X (N+1) r ω)≤r) := by
    let z := spectralGridPoint (E-R.width) (E+R.width) t H mgrid ngrid j
    have hz := spectralGridPoint_mem hab htH hmg hng j
    have hreg := R.regular t H ht hH z hz
    have hh := W.schur_sources_uniform_on_branch (N:=N) P hP D z.re z.im t ht hz.2.1 ω
      R.bound r (R.inverseConstant*H) A R.bound_pos.le hr hr1 (mul_nonneg R.inverseConstant_pos.le hposH.le) hA
    simp only [Complex.re_add_im] at hh
    exact hh hreg.1 hreg.2.1 hb hInvSmall (hcon j) S hSstar hSV T hTstar hTV
  have hresult := W.entrywiseDysonError_rectangle_descent P hP D ω
    (E-R.width) (E+R.width) t H hab ht htH mgrid ngrid hmg hng
    R.bound R.bound r (P.branchDysonScale ((N+1:ℕ):ℝ) t R.bound (R.inverseConstant*H) A)
    (P.branchLinearScale ((N+1:ℕ):ℝ) t R.bound A)
    (roughRectangleInverseScale t A) R.lipschitz R.bound_pos.le R.bound_pos.le hr
    (P.branchDysonScale_nonneg (by positivity) ht.le R.bound_pos.le (mul_nonneg R.inverseConstant_pos.le hposH.le) hA)
    (P.branchLinearScale_nonneg hA) (by unfold roughRectangleInverseScale; positivity) R.lipschitz_pos.le
    (fun z hz=>(R.regular t H ht hH z hz).1)
    (fun z hz=>(R.regular t H ht hH z hz).2.2.1)
    (R.lip t H ht) hG hinit hbranchSmall
    (fun j hb=>(hsource j hb).1) (fun j hb=>(hsource j hb).2) hgap
  intro z hz
  convert hresult z hz using 1
  unfold Pencil.branchErrorScale Pencil.entrywiseImprovementScale rectangleLipschitzScale
  congr 2
  ring

end WignerInput
end PolynomialWigner
