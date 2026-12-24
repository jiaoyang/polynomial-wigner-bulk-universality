import PolynomialWigner.SharpEntrywiseBranch
import PolynomialWigner.SpectralGridUpperCover
import PolynomialWigner.ConditionRRectangle
import PolynomialWigner.EntrywiseSpectralDescent

/-! The sharp square-root scale transfers from the actual source grid to the
whole rectangle, using a grid point above each queried imaginary part. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem sharp_entrywise_rectangle (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E : ℝ) (R : RegularRectangleControl D E)
    (ω : Ω) (t A r : ℝ) (ht : 0<t) (ht1 : t≤1) (hnt : 1≤((N+1:ℕ):ℝ)*t)
    (hA : 1≤A) (hr : 0≤r) (hr1 : r≤1) (mesh : ℕ) (hmesh : 0<mesh)
    (hInv : (d+1:ℝ)^2*r*R.inverseConstant≤1/2)
    (hStable : (R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖)*r≤1/2)
    (S : P.SchurRepresentation (fun r=>W.X (N+1) r ω))
    (hSD : L2ActionBound S.D A) (hSV : L2ActionBound S.V A)
    (T : (i : Fin (N+1))→P.SchurRepresentation (inputMinor (fun r=>W.X (N+1) r ω) i))
    (hTD : ∀i,L2ActionBound (T i).D A) (hTV : ∀i,L2ActionBound (T i).V A)
    (hcon : ∀j : Fin (mesh+1) × Fin (mesh+1),W.SchurConcentrationAt (N:=N) P
      (spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j) A ω)
    (hweak : ∀j : Fin (mesh+1) × Fin (mesh+1),P.entrywiseDysonError D
      (spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j) (fun r=>W.X (N+1) r ω)≤r) :
    ∀z∈spectralRectangle (E-R.width) (E+R.width) t 1,
      P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)≤
        P.sharpEntrywiseConstant R.bound R.bound R.inverseConstant*A^2/
          (Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt z.im)+
        rectangleLipschitzScale ((N+1:ℕ):ℝ) t A R.lipschitz*((2*R.width+1)/(mesh:ℝ)) := by
  have hA0 := zero_le_one.trans hA
  have hab : E-R.width≤E+R.width := by linarith [R.width_pos]
  have hSstar : L2ActionBound S.D.conjTranspose A := by rw [S.hermitian_D]; exact hSD
  have hTstar i : L2ActionBound (T i).D.conjTranspose A := by rw [(T i).hermitian_D]; exact hTD i
  have hK : 0<P.sharpEntrywiseConstant R.bound R.bound R.inverseConstant :=
    P.sharpEntrywiseConstant_pos R.bound_pos.le R.bound_pos.le R.inverseConstant_pos.le
  have hRough : 0≤roughRectangleInverseScale t A := by unfold roughRectangleInverseScale; positivity
  have hLip : 0≤rectangleLipschitzScale ((N+1:ℕ):ℝ) t A R.lipschitz := by
    unfold rectangleLipschitzScale
    have h := R.lipschitz_pos
    positivity
  have hG : ∀z∈spectralRectangle (E-R.width) (E+R.width) t 1,∀i j,
      ‖P.physicalResolvent z (fun r=>W.X (N+1) r ω) i j‖≤roughRectangleInverseScale t A := by
    intro z hz i j
    have hη := ht.trans_le hz.2.1
    have hg := S.inverse_l2_bound_allHeight z.re z.im A A hη hA0 hA0 hSD hSV
    rw [Complex.re_add_im] at hg
    apply physicalBlocks_norm_le_of_action _ _ hRough (hg.mono (by positivity) ?_) i j
    unfold roughRectangleInverseScale
    gcongr
    exact hz.2.1
  have hgrid (j : Fin (mesh+1) × Fin (mesh+1)) :
      P.entrywiseDysonError D (spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j)
        (fun r=>W.X (N+1) r ω)≤
      P.sharpEntrywiseConstant R.bound R.bound R.inverseConstant*A^2/
        (Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt (spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j).im) := by
    let z := spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j
    have hz := spectralGridPoint_mem hab ht1 hmesh hmesh j
    have hη := ht.trans_le hz.2.1
    have hreg := R.regular t 1 ht le_rfl z hz
    simp only [mul_one] at hreg
    have hnη : 1≤((N+1:ℕ):ℝ)*z.im := hnt.trans (mul_le_mul_of_nonneg_left hz.2.1 (by positivity))
    have hh := W.entrywise_squareRoot_bound_on_branch (N:=N) P hP D z.re z.im hη hz.2.2 hnη ω
      R.bound R.bound r R.inverseConstant A R.bound_pos.le R.bound_pos.le hr hr1 R.inverseConstant_pos.le hA
    simp only [Complex.re_add_im] at hh
    exact hh hreg.1 hreg.2.1 hreg.2.2.1 (hweak j) hInv hStable (hcon j) S hSstar hSV T hTstar hTV
  intro z hz
  obtain ⟨j,habove,hclose⟩ := spectralGridPoint_cover_above hmesh hmesh hz
  let w := spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j
  have hw := spectralGridPoint_mem hab ht1 hmesh hmesh j
  have hzpos := ht.trans_le hz.2.1
  have hwpos := ht.trans_le hw.2.1
  have hstep := P.entrywiseDysonError_spectral_step hP D _ (fun r=>W.hermitian _ r ω)
    z w hzpos.ne' hwpos.ne' (roughRectangleInverseScale t A) R.lipschitz hRough R.lipschitz_pos.le
    (hG z hz) (hG w hw) (R.lip t 1 ht z hz w hw)
  have hscale : P.sharpEntrywiseConstant R.bound R.bound R.inverseConstant*A^2/
        (Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt w.im)≤
      P.sharpEntrywiseConstant R.bound R.bound R.inverseConstant*A^2/
        (Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt z.im) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habove) (Real.sqrt_nonneg _))
  have hclose' : ‖z-w‖≤(2*R.width+1)/(mesh:ℝ) := by
    apply hclose.trans
    have hn : (0:ℝ)<mesh := by exact_mod_cast hmesh
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right hn).mpr
    nlinarith
  exact hstep.trans (add_le_add ((hgrid j).trans hscale) (mul_le_mul_of_nonneg_left hclose' hLip))

end WignerInput
end PolynomialWigner
