import PolynomialWigner_Paper.MicroSum
import PolynomialWigner.SchurFamilyMicroscopicEntries
import PolynomialWigner.PolynomialSchurFiniteFamily

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

open scoped Topology

def floorHeight (N : ℕ) (ξ : ℝ) := (N:ℝ)^(ξ-1)
def refHeight (N : ℕ) := (N:ℝ)^(-(7:ℝ)/10)
def refPoint (E : ℝ) (N : ℕ) := upper E (refHeight N)

structure Near (E M ξ : ℝ) (N : ℕ) (z : ℂ) : Prop where
  off : z.im ≠ 0
  depth : 1/|z.im| ≤ M*N
  close : ‖z-(E:ℂ)‖ ≤ floorHeight N ξ/2

theorem floorScale (hn : 0 < N) (ξ : ℝ) : floorHeight N ξ * N = (N:ℝ)^ξ := by
  rw [floorHeight,Real.rpow_sub (by positivity : 0 < (N:ℝ)),Real.rpow_one,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]

theorem floorSmall {ξ : ℝ} (hx : ξ < 1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N in atTop, floorHeight N ξ ≤ r := by
  have he : Tendsto (fun N => floorHeight N ξ) atTop (𝓝 0) := by
    unfold floorHeight
    rw [show ξ-1 = -(1-ξ) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hx)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop)
  exact he.eventually (ge_mem_nhds hr)

theorem nearCompact {σ ξ : ℝ} (E : ℝ) (hs : 0 < σ) (hx : 0 < ξ)
    (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N in atTop,
      ∀ w ∈ T, Near E M ξ N (spectralParameter N E σ w) := by
  by_cases hne : T.Nonempty
  · obtain ⟨R,hR⟩ := (ht.image continuous_norm).bddAbove
    obtain ⟨v,hv,hm⟩ := ht.exists_isMinOn hne Complex.continuous_im.abs.continuousOn
    have hp := abs_pos.mpr (hoff v hv)
    refine ⟨σ/|v.im|,by positivity,?_⟩
    filter_upwards [eventually_constant_le_nat_rpow (2*R/σ) ξ hx,
      eventually_gt_atTop 0] with N hN hn w hw
    have hw' : ‖w‖ ≤ R := hR ⟨w,hw,rfl⟩
    have hn' : 0 < (N:ℝ) := by positivity
    constructor
    · rw [spectralParameter_im]
      exact div_ne_zero (hoff w hw) (by positivity)
    · rw [spectralParameter_im,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)*σ),
        div_div_eq_mul_div,one_mul]
      exact (div_le_div_of_nonneg_left (by positivity) hp (hm hw)).trans_eq (by ring)
    · rw [spectralParameter_norm_sub,abs_of_pos hs,div_le_iff₀ (by positivity)]
      rw [← floorScale hn,div_le_iff₀ hs] at hN
      linarith
  exact ⟨1,one_pos,Eventually.of_forall (fun _ w hw => (hne ⟨w,hw⟩).elim)⟩

theorem Near.height {M ξ : ℝ} (a : Near E M ξ N z) :
    |z.im| ≤ floorHeight N ξ := by
  have h := (Complex.abs_im_le_norm (z-(E:ℂ))).trans a.close
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at h
  linarith [abs_nonneg z.im]

theorem Near.real {M ξ : ℝ} (a : Near E M ξ N z) :
    |z.re-E| ≤ floorHeight N ξ := by
  have h := (Complex.abs_re_le_norm (z-(E:ℂ))).trans a.close
  simp only [Complex.sub_re,Complex.ofReal_re] at h
  linarith [abs_nonneg (z.re-E)]

#print axioms nearCompact
end PolynomialWigner.Paper45
