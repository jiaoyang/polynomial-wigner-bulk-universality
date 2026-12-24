import PolynomialWigner.MicroscopicStochasticDecomposition

/-! Deterministic geometry of compact microscopic parameters and the
N^(-5/6) comparison point. Constants are uniform in the parameter sequence. -/
noncomputable section
open scoped Topology
open Filter
namespace PolynomialWigner

/-- Uniform norm displacement of the physical microscopic parameter. -/
theorem spectralParameter_norm_sub (N : ℕ) (E σ : ℝ) (w : ℂ) :
    ‖spectralParameter N E σ w-(E:ℂ)‖=‖w‖/((N:ℝ)*|σ|) := by
  simp [spectralParameter,norm_div,norm_mul]

/-- The microscopic imaginary part has the expected scalar normalization. -/
theorem spectralParameter_im (N : ℕ) (E σ : ℝ) (w : ℂ) :
    (spectralParameter N E σ w).im=w.im/((N:ℝ)*σ) := by
  simp only [spectralParameter,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    Complex.add_im,Complex.ofReal_im,Complex.div_ofReal_im,zero_add]

/-- Every bounded microscopic parameter sequence lies in the mesoscopic
window and is at most a fixed multiple of N^(-5/6) from the comparison point. -/
theorem microscopic_parameters_comparison_geometry (E σ R : ℝ) (hσ : 0<σ) (hR : 0≤R)
    (w : ℕ → ℂ) (hw : ∀ᶠ N in atTop, ‖w N‖≤R) :
    ∀ᶠ N : ℕ in atTop,
      ‖spectralParameter N E σ (w N)-(E:ℂ)‖≤(N:ℝ)^(-(2:ℝ)/3)/2 ∧
      ‖((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)-(E:ℂ)‖≤(N:ℝ)^(-(2:ℝ)/3)/2 ∧
      ‖spectralParameter N E σ (w N)-((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖≤
        (R/σ+1)*(N:ℝ)^(-(5:ℝ)/6) := by
  filter_upwards [hw,eventually_constant_le_nat_rpow (2*(R/σ+1)) ((1:ℝ)/6) (by norm_num),
    eventually_ge_atTop 1] with N hwN hlarge hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast hN
  have hη : 0<(N:ℝ)^(-(5:ℝ)/6) := Real.rpow_pos_of_pos hn _
  have hr : 0≤R/σ := div_nonneg hR hσ.le
  have hsmall : (N:ℝ)⁻¹≤(N:ℝ)^(-(5:ℝ)/6) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hmicro : ‖spectralParameter N E σ (w N)-(E:ℂ)‖≤(R/σ)*(N:ℝ)^(-(5:ℝ)/6) := by
    rw [spectralParameter_norm_sub,abs_of_pos hσ]
    calc
      _ ≤ R/((N:ℝ)*σ) := div_le_div_of_nonneg_right hwN (by positivity)
      _ = (R/σ)*(N:ℝ)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hr
  have href : ‖((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)-(E:ℂ)‖=(N:ℝ)^(-(5:ℝ)/6) := by
    simp [norm_mul,abs_of_pos hη]
  have hwindow : (R/σ+1)*(N:ℝ)^(-(5:ℝ)/6)≤(N:ℝ)^(-(2:ℝ)/3)/2 := by
    have hh := mul_le_mul_of_nonneg_right hlarge hη.le
    have he : (N:ℝ)^((1:ℝ)/6)*(N:ℝ)^(-(5:ℝ)/6)=(N:ℝ)^(-(2:ℝ)/3) := by
      rw [← Real.rpow_add hn]
      norm_num
    rw [he] at hh
    nlinarith
  refine ⟨hmicro.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans hwindow),?_,?_⟩
  · rw [href]
    exact (le_mul_of_one_le_left hη.le (by linarith)).trans hwindow
  · have hh := norm_sub_le_norm_sub_add_norm_sub
      (spectralParameter N E σ (w N)) (E:ℂ)
      ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)
    rw [norm_sub_rev (E:ℂ),href] at hh
    exact hh.trans ((add_le_add_right hmicro _).trans_eq (by ring))

/-- The scalar count estimate can be applied uniformly to a bounded
microscopic family that stays a positive distance from the real axis. -/
theorem microscopic_parameter_count_geometry (N : ℕ) (hN : 1≤N)
    (E σ R m : ℝ) (hσ : 0<σ) (hR : 0≤R) (hm : 0<m)
    (w : ℂ) (hw : ‖w‖≤R) (hwi : m≤|w.im|) :
    let t := 2*(R/σ+1)/(N:ℝ)
    1/(N:ℝ)≤t ∧ (spectralParameter N E σ w).im≠0 ∧
      ‖spectralParameter N E σ w-(E:ℂ)‖≤t/2 ∧
      t/|(spectralParameter N E σ w).im| ≤2*(R+σ)/m := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0≤R/σ := div_nonneg hR hσ.le
  have hwi0 : 0< |w.im| := hm.trans_le hwi
  have hwne : w.im≠0 := abs_pos.mp hwi0
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hn.le
  · rw [spectralParameter_im]
    exact div_ne_zero hwne (mul_ne_zero hn.ne' hσ.ne')
  · rw [spectralParameter_norm_sub,abs_of_pos hσ]
    calc
      _ ≤ R/((N:ℝ)*σ) := div_le_div_of_nonneg_right hw (by positivity)
      _ = (R/σ)/(N:ℝ) := div_mul_eq_div_div_swap R (N:ℝ) σ
      _ ≤ (R/σ+1)/(N:ℝ) := div_le_div_of_nonneg_right (by linarith) hn.le
      _ = _ := by ring
  · rw [spectralParameter_im,abs_div,abs_of_pos (mul_pos hn hσ)]
    have he : (2*(R/σ+1)/(N:ℝ))/(|w.im| /((N:ℝ)*σ))=2*(R+σ)/|w.im| := by
      field_simp [hn.ne',hσ.ne',ne_of_gt hwi0]
      ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) hm hwi

/-- The same count geometry at the comparison point has bounded ratio two. -/
theorem comparison_parameter_count_geometry (N : ℕ) (hN : 1≤N) (E : ℝ) :
    let η := (N:ℝ)^(-(5:ℝ)/6)
    let z := (E:ℂ)+(η:ℂ)*Complex.I
    1/(N:ℝ)≤2*η ∧ z.im≠0 ∧ ‖z-(E:ℂ)‖≤(2*η)/2 ∧ (2*η)/|z.im| ≤2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hη : 0<(N:ℝ)^(-(5:ℝ)/6) := Real.rpow_pos_of_pos hn _
  dsimp only
  have hsmall : 1/(N:ℝ)≤(N:ℝ)^(-(5:ℝ)/6) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
  refine ⟨hsmall.trans (by linarith),by simpa using hη.ne',?_,?_⟩
  · simp [norm_mul,abs_of_pos hη]
  · simp [abs_of_pos hη,hη.ne']

end PolynomialWigner
