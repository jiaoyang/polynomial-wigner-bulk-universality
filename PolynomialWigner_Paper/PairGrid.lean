import PolynomialWigner_Paper.Moments
import PolynomialWigner.SpectralRectangleGrid
import PolynomialWigner.UniformHighMomentEvents

noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner.Paper45
variable {N : ℕ} {E r γ : ℝ}
set_option maxHeartbeats 950000

abbrev Mesh (N : ℕ) := Fin (N^10+1)
abbrev SignedMesh (N : ℕ) := Bool × Mesh N
abbrev PairGrid (N : ℕ) := Mesh N × SignedMesh N × SignedMesh N

def level (N : ℕ) (γ : ℝ) := (N:ℝ)^(γ-1)
def spacing (N : ℕ) := 1/(N:ℝ)^10

def meshIm (γ : ℝ) (i : SignedMesh N) :=
  let t := affineMesh (level N γ) 1 (N^10) i.2
  if i.1 then t else -t

def meshZ (E r γ : ℝ) (j : Mesh N) (i : SignedMesh N) : ℂ :=
  ⟨affineMesh (E-r) (E+r) (N^10) j,meshIm γ i⟩

def meshPair (E r γ : ℝ) (i : PairGrid N) :=
  (meshZ E r γ i.1 i.2.1,meshZ E r γ i.1 i.2.2)

theorem meshRange (hn : 0 < N) (hg : γ ≤ 1) (i : SignedMesh N) :
    (0 < |meshIm γ i|) ∧ level N γ ≤ |meshIm γ i| ∧ |meshIm γ i| ≤ 1 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hl : 0 < level N γ := Real.rpow_pos_of_pos (by positivity) _
  have hu : level N γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
  have h := affineMesh_mem hu (show 0 < N^10 by positivity) i.2
  have ht := hl.trans_le h.1
  unfold meshIm
  dsimp only
  split <;> simp only [abs_neg,abs_of_pos ht] <;> exact ⟨ht,h.1,h.2⟩

theorem meshValid (hn : 0 < N) (hr : 0 < r) (hg : γ ≤ 1) (i : PairGrid N) :
    Pair E r 1 γ N (meshPair E r γ i).1 (meshPair E r γ i).2 := by
  obtain ⟨h1,h2,h3⟩ := meshRange hn hg i.2.1
  obtain ⟨h4,h5,h6⟩ := meshRange hn hg i.2.2
  refine ⟨rfl,?_,abs_pos.mp h1,abs_pos.mp h4,le_min h2 h5,h3,h6⟩
  have ht := affineMesh_mem (show E-r ≤ E+r by linarith) (show 0<N^10 by positivity) i.1
  change |affineMesh (E-r) (E+r) _ _ - E| ≤ r
  exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem meshImCover (hn : 0 < N) (y : ℝ) (hl : level N γ ≤ |y|) (hu : |y| ≤ 1) :
    ∃ i : SignedMesh N, |y-meshIm γ i| ≤ spacing N := by
  obtain ⟨i,hi⟩ := affineMesh_cover (show 0<N^10 by positivity)
    (show |y| ∈ Set.Icc (level N γ) 1 from ⟨hl,hu⟩)
  have h0 : 0 ≤ level N γ := Real.rpow_nonneg (by positivity) _
  rw [Nat.cast_pow] at hi
  have hh := hi.trans (div_le_div_of_nonneg_right (sub_le_self _ h0) (by positivity))
  rcases le_total 0 y with h|h
  · exact ⟨(true,i),by simpa [meshIm,spacing,abs_of_nonneg h] using hh⟩
  refine ⟨(false,i),?_⟩
  rw [abs_of_nonpos h,sub_eq_add_neg,← neg_add,abs_neg] at hh
  simpa [meshIm,spacing,sub_eq_add_neg] using hh

theorem meshCover (hn : 0 < N) (hs : r ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {z w : ℂ} (h : Pair E r 1 γ N z w) :
    ∃ i : PairGrid N,
      ‖z-(meshPair E r γ i).1‖ ≤ 3*spacing N ∧
      ‖w-(meshPair E r γ i).2‖ ≤ 3*spacing N ∧
      height z w ≤ 2*height (meshPair E r γ i).1 (meshPair E r γ i).2 := by
  obtain ⟨j,hj⟩ := affineMesh_cover (show 0 < N^10 by positivity)
    (show z.re ∈ Set.Icc (E-r) (E+r) by
      have := abs_le.mp h.2.1
      constructor <;> linarith)
  have h0 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hx : |z.re-affineMesh (E-r) (E+r) (N^10) j| ≤ 2*spacing N := by
    rw [Nat.cast_pow] at hj
    apply hj.trans
    unfold spacing
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hy (y : ℂ) (hre : y.re=z.re) (hl : level N γ ≤ |y.im|) (hu : |y.im| ≤ 1) :
      ∃ i : SignedMesh N, ‖y-meshZ E r γ j i‖ ≤ 3*spacing N ∧
        |y.im| ≤ 2*|(meshZ E r γ j i).im| := by
    obtain ⟨i,hi⟩ := meshImCover hn y.im hl hu
    refine ⟨i,?_,?_⟩
    · apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simp only [Complex.sub_re,Complex.sub_im,meshZ,hre]
      linarith
    change |y.im| ≤ 2 * |meshIm γ i|
    have ht := heightScale hn hg (meshRange hn hg' i).2.1
    have hu' : spacing N ≤ |meshIm γ i| := by
      apply le_trans (one_div_le_one_div_of_le (by positivity : 0 < (N:ℝ))
        (le_self_pow₀ h0 (show 10 ≠ 0 by decide)))
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact ht
    linarith [abs_sub_abs_le_abs_sub y.im (meshIm γ i)]
  obtain ⟨a,ha,ha'⟩ := hy z rfl (h.2.2.2.2.1.trans (min_le_left _ _)) h.2.2.2.2.2.1
  obtain ⟨b,hb,hb'⟩ := hy w h.1.symm (h.2.2.2.2.1.trans (min_le_right _ _)) h.2.2.2.2.2.2
  refine ⟨(j,a,b),ha,hb,?_⟩
  unfold height
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact min_le_min ha' hb'

#print axioms meshCover
end PolynomialWigner.Paper45
