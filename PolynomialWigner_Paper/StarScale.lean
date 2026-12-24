import PolynomialWigner_Paper.RegularMean
import PolynomialWigner_Paper.MeasurableWindow

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

open scoped Topology

def starArg (E : ℝ) (N : ℕ) (s : Bool) :=
  if s then upper E (etaStar N) else star (upper E (etaStar N))

theorem starRe (E : ℝ) (N : ℕ) (s : Bool) : (starArg E N s).re = E := by
  cases s <;> simp [starArg,upper]

theorem starIm (E : ℝ) {N : ℕ} (hn : 0 < N) (s : Bool) :
    |(starArg E N s).im| = etaStar N := by
  have he : 0 < etaStar N := Real.rpow_pos_of_pos (by positivity) _
  cases s <;> simp [starArg,upper,abs_of_pos he]

theorem starPair (hr : 0 < r) (hn : 0 < N) (hh : etaStar N ≤ h) (s t : Bool) :
    Pair E r h (2/5) N (starArg E N s) (starArg E N t) := by
  have he : 0 < etaStar N := Real.rpow_pos_of_pos (by positivity) _
  have h1 (u : Bool) : (starArg E N u).im ≠ 0 :=
    abs_pos.mp (by rwa [starIm E hn u])
  exact ⟨by rw [starRe,starRe],by simpa [starRe] using hr.le,h1 s,h1 t,
    by rw [height,starIm E hn,starIm E hn,min_self,show (2:ℝ)/5-1 = -3/5 by norm_num]; exact le_rfl,
    (starIm _ hn s).le.trans hh,(starIm _ hn t).le.trans hh⟩

theorem starRates (hn : 0 < N) :
    threeRates N (etaStar N) ≤ 3 := by
  have hN : 0 < (N:ℝ) := by positivity
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  unfold threeRates etaStar
  have hu (a b : ℝ) (hab : 0 ≤ a+(-(3:ℝ)/5)*b) :
      1/((N:ℝ)^a*((N:ℝ)^(-(3:ℝ)/5))^b) ≤ 1 := by
    rw [← Real.rpow_mul hN.le,← Real.rpow_add hN]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (Real.one_le_rpow hn' hab) |>.trans (by norm_num)
  have h1 := hu 2 3 (by norm_num)
  have h2 := hu 1 (3/2) (by norm_num)
  have h3 := hu (3/2) (5/2) (by norm_num)
  rw [Real.rpow_two,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h1
  rw [Real.rpow_one] at h2
  linarith only [h1,h2,h3]

theorem starSmall (hh : 0 < h) : ∀ᶠ N in atTop, etaStar N ≤ h := by
  have he : Tendsto etaStar atTop (𝓝 0) := by
    unfold etaStar
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (show (0:ℝ)<3/5 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop)
  exact he.eventually (ge_mem_nhds hh)

#print axioms starRates
end PolynomialWigner.Paper45
