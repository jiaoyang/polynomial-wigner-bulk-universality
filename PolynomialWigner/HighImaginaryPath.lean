import PolynomialWigner.PhysicalFockBounds
import PolynomialWigner.TraceConcentrationTools

/-! Polynomially increasing imaginary height escapes every compact set. -/
noncomputable section
open Filter Bornology
open scoped Topology
namespace PolynomialWigner

def highImaginaryParameter (E γ : ℝ) (N : ℕ) : ℂ :=
  (E:ℂ)+Complex.ofReal (((N+1:ℕ):ℝ)^γ)*Complex.I

@[simp] theorem highImaginaryParameter_im (E γ : ℝ) (N : ℕ) :
    (highImaginaryParameter E γ N).im=((N+1:ℕ):ℝ)^γ := by
  simp [highImaginaryParameter]

theorem highImaginaryParameter_im_pos (E γ : ℝ) (N : ℕ) :
    0<(highImaginaryParameter E γ N).im := by
  rw [highImaginaryParameter_im]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem tendsto_highImaginaryParameter (E γ : ℝ) (hγ : 0<γ) :
    Tendsto (highImaginaryParameter E γ) atTop (cocompact ℂ) := by
  rw [←Metric.cobounded_eq_cocompact]
  apply tendsto_norm_atTop_iff_cobounded.mp
  have hpow := (tendsto_rpow_atTop hγ).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply tendsto_atTop_mono _ hpow
  intro N
  calc
    (((N+1:ℕ):ℝ)^γ)=(highImaginaryParameter E γ N).im := (highImaginaryParameter_im E γ N).symm
    _≤|(highImaginaryParameter E γ N).im| := le_abs_self _
    _≤‖highImaginaryParameter E γ N‖ := Complex.abs_im_le_norm _

/-- Escape at increasing imaginary height is uniform over all real parts. -/
theorem eventually_highImaginary_close_of_tendsto
    {A : Type*} [SeminormedAddCommGroup A] {F : ℂ → A} {L : A}
    (hF : Tendsto F (cocompact ℂ) (𝓝 L)) {γ ε : ℝ} (hγ : 0<γ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀E : ℝ,‖F (highImaginaryParameter E γ N)-L‖<ε := by
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hF).eventually (gt_mem_nhds hε)
  rw [←Metric.cobounded_eq_cocompact] at he
  obtain ⟨R,_,hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp he
  have hp := (tendsto_rpow_atTop hγ).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [hp.eventually (eventually_ge_atTop R)] with N hN E
  apply hR
  calc
    R≤((N+1:ℕ):ℝ)^γ := hN
    _=(highImaginaryParameter E γ N).im := (highImaginaryParameter_im E γ N).symm
    _≤|(highImaginaryParameter E γ N).im| := le_abs_self _
    _≤‖highImaginaryParameter E γ N‖ := Complex.abs_im_le_norm _

theorem highImaginary_cutoff_quotient (γ : ℝ) (N : ℕ) :
    ((((N+1:ℕ):ℝ)^(γ/4))^2)/(((N+1:ℕ):ℝ)^γ)=((N+1:ℕ):ℝ)^(-γ/2) := by
  have hp : (0:ℝ)<(N+1:ℕ) := by positivity
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_sub hp]
  congr 1
  norm_num
  ring

end PolynomialWigner
