import PolynomialWigner_Paper.Jets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Matrix Filter
open scoped Topology
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {d N : ℕ} {U : PairMatrix d N} {f g : PairMatrix d N → ℂ}
set_option maxHeartbeats 950000

def openPairs (d N : ℕ) := {L : PairMatrix d N | Valid L}

theorem validOpen : IsOpen (openPairs d N) := by
  apply isOpen_iff_mem_nhds.mpr
  intro L h
  change ∀ᶠ T in 𝓝 L, ∀ s, IsUnit (T s)
  apply eventually_all.mpr
  intro s
  have hn := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (h s))
  filter_upwards [(continuous_apply s).matrix_det.continuousAt.eventually_ne hn] with T ht
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)

def tangent (V : Full d N) : PairMatrix d N := fun _ => -V

theorem shiftedD (L : PairMatrix d N) (V : Full d N) :
    HasDerivAt (shifted L V) (tangent V) 0 := by
  have he : shifted L V = fun t : ℝ => L + t • tangent V := by
    funext t s
    simp [shifted,tangent,sub_eq_add_neg]
  rw [he]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (tangent V)).const_add L

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
abbrev SmoothPair (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (f : PairMatrix d N → ℂ) := ContDiffOn 𝕜 ⊤ f (openPairs d N)

theorem stepDerivative (hf : SmoothPair 𝕜 f) (L : PairMatrix d N) (hL : Valid L)
    (V : Full d N) :
    HasDerivAt (fun t => f (shifted L V t)) (fderiv 𝕜 f L (tangent V)) 0 := by
  have hd := ((hf.contDiffAt (validOpen.mem_nhds hL)).differentiableAt
    (by exact le_top)).hasFDerivAt.restrictScalars ℝ
  have hs : shifted L V 0 = L := by funext b; simp [shifted]
  have hh : HasFDerivAt f ((fderiv 𝕜 f L).restrictScalars ℝ) (shifted L V 0) := hs.symm ▸ hd
  exact hh.comp_hasDerivAt 0 (shiftedD L V)

theorem smoothAlong (hf : SmoothPair 𝕜 f) (U : PairMatrix d N) (l : List Bool) :
    SmoothPair 𝕜 (along U f l) := by
  induction l with
  | nil => exact hf
  | cons s l ih =>
    apply ((ih.fderiv_of_isOpen validOpen (m:=⊤) le_top).clm_apply
      (contDiffOn_const (c:=tangent (U s)))).congr
    intro L hL
    exact (stepDerivative ih L hL (U s)).deriv
end

theorem alongD (hf : SmoothPair ℝ f) (U : PairMatrix d N) (l : List Bool)
    (L : PairMatrix d N) (hL : Valid L) (s : Bool) :
    HasDerivAt (fun t => along U f l (shifted L (U s) t)) (along U f (s::l) L) 0 := by
  exact (stepDerivative (smoothAlong hf U l) L hL (U s)).differentiableAt.hasDerivAt

private theorem applySecond {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → E} {v : E} (hc : HasDerivAt c v 0)
    {g : E → E →L[ℝ] ℂ} {g' : E →L[ℝ] E →L[ℝ] ℂ}
    (hg : HasFDerivAt g g' (c 0)) (w : E) :
    HasDerivAt (fun t => g (c t) w) (g' v w) 0 := by
  simpa only [map_zero,add_zero,Function.comp_apply] using
    (hg.comp_hasDerivAt 0 hc).clm_apply (hasDerivAt_const (0:ℝ) w)

theorem alongTwo (hf : SmoothPair ℝ f) (U : PairMatrix d N) (s b : Bool)
    (L : PairMatrix d N) (hL : Valid L) :
    along U f [s,b] L = fderiv ℝ (fderiv ℝ f) L (tangent (U s)) (tangent (U b)) := by
  have ha := (hf.fderiv_of_isOpen validOpen (m:=⊤) le_top).contDiffAt (x:=L)
    (validOpen.mem_nhds hL)
  have hd := (ha.differentiableAt le_top).hasFDerivAt
  have hs : shifted L (U s) 0 = L := by funext t; simp [shifted]
  have he : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) L) (shifted L (U s) 0) := by
    rw [hs]; exact hd
  have hh := applySecond (shiftedD L (U s)) he (tangent (U b))
  rw [along]
  apply HasDerivAt.deriv
  apply hh.congr_of_eventuallyEq
  filter_upwards [validNear L hL (U s)] with t ht
  exact (stepDerivative hf _ ht (U b)).deriv

theorem alongPerm (hf : SmoothPair ℝ f) (U : PairMatrix d N)
    {l m : List Bool} (hp : l.Perm m) (L : PairMatrix d N) (hL : Valid L) :
    along U f l L = along U f m L := by
  induction hp generalizing L with
  | nil => rfl
  | cons s h ih =>
    rw [along,along]
    apply EventuallyEq.deriv_eq
    filter_upwards [validNear L hL (U s)] with t ht using ih _ ht
  | swap s b l =>
    have h := smoothAlong hf U l
    exact (alongTwo h U b s L hL).trans
      (((h.contDiffAt (validOpen.mem_nhds hL)).isSymmSndFDerivAt le_top).eq _ _ |>.trans
        (alongTwo h U s b L hL).symm)
  | trans _ _ i j => exact (i L hL).trans (j L hL)

#print axioms alongPerm
end PolynomialWigner.Paper45
