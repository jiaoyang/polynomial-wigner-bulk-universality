import PolynomialWigner_Paper.JetEst

noncomputable section
open Matrix Filter
open scoped Topology
namespace PolynomialWigner.Paper45
variable {d N : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 900000

abbrev PairMatrix (d N : ℕ) := Bool → Full d N

def shifted (L : PairMatrix d N) (U : Full d N) (t : ℝ) : PairMatrix d N :=
  fun s => L s - t • U

def Valid (L : PairMatrix d N) := ∀ s, IsUnit (L s)

def along (U : PairMatrix d N) (f : PairMatrix d N → ℂ) : List Bool → PairMatrix d N → ℂ
  | [], L => f L
  | s::l, L => deriv (fun t => along U f l (shifted L (U s) t)) 0

def invs (L : PairMatrix d N) : PairMatrix d N := fun s => (L s)⁻¹
def value (A : InternalMatrix d) (U : PairMatrix d N) (e : SupportedResolventWord)
    (l : List Bool) (L : PairMatrix d N) : Blocks d N :=
  SupportedResolventWord.eval (singleBlock (invs L)) (pairBlock (invs L) A)
    (fun s => physicalBlocks (U s)) (derivatives e l)

theorem validNear (L : PairMatrix d N) (h : Valid L) (V : Full d N) :
    ∀ᶠ t : ℝ in 𝓝 0, Valid (shifted L V t) := by
  rw [show (fun t => Valid (shifted L V t)) = fun t => ∀ s, IsUnit (shifted L V t s) from rfl]
  apply eventually_all.mpr
  intro s
  have hu : (shifted L V 0 s).det ≠ 0 := by
    simpa [shifted] using isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (h s))
  have ht : Continuous (fun t => (shifted L V t s).det) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  filter_upwards [ht.continuousAt.eventually_ne hu] with t ht
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)

theorem inverseD (L : PairMatrix d N) (h : Valid L) (V : Full d N) (s : Bool) :
    HasDerivAt (fun t => singleBlock (invs (shifted L V t)) s)
      (singleBlock (invs L) s * physicalBlocks V * singleBlock (invs L) s) 0 := by
  have h0 : IsUnit (L s - (0:ℝ) • V) := by simpa using h s
  have hv := affine_inverse_hasDerivAt (L s) V (0:ℝ) h0
  let φ : Full d N →L[ℝ] Blocks d N :=
    ((physicalBlocks (m:=Fin (d+1)) (n:=Fin N)).toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hd := φ.hasFDerivAt.comp_hasDerivAt 0 hv
  simp only [zero_smul,sub_zero,← Matrix.nonsing_inv_eq_ringInverse] at hd
  simp only [singleBlock,invs,shifted,← map_mul]
  exact hd

theorem valueD (L : PairMatrix d N) (h : Valid L) (A : InternalMatrix d) (U : PairMatrix d N)
    (s : Bool) (e : SupportedResolventWord) (l : List Bool) :
    HasDerivAt (fun t => value A U e l (shifted L (U s) t)) (value A U e (s::l) L) 0 := by
  let G := fun b t => singleBlock (invs (shifted L (U s) t)) b
  let Y := fun t => pairBlock (invs (shifted L (U s) t)) A
  have hs : shifted L (U s) 0 = L := by funext b; simp [shifted]
  have hg (b) : HasDerivAt (G b) (G b 0 * physicalBlocks (U s) * G b 0) 0 := by
    simpa only [G,hs] using inverseD L h (U s) b
  have hy : HasDerivAt Y (G false 0*physicalBlocks (U s)*Y 0 +
      Y 0*physicalBlocks (U s)*G true 0) 0 := by
    simpa only [Y,pairBlock,G,Matrix.mul_assoc] using
      ((hg false).mul_const (physicalLift A)).mul (hg true)
  have hv := SupportedResolventWord.hasDerivAt_eval (derivatives e l) G Y
    (fun b => physicalBlocks (U b)) s 0 hg hy
  simp only [G,Y,hs] at hv
  exact hv

theorem meanD {f : ℝ → Blocks d N} {f' : Blocks d N} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => mean (f t)) (mean f') 0 := by
  let φ : Blocks d N →L[ℝ] InternalMatrix d :=
    (((N:ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℂ (InternalMatrix d)).restrictScalars ℝ).toContinuousLinearMap
  exact φ.hasFDerivAt.comp_hasDerivAt 0 hf

theorem traceD {f : ℝ → InternalMatrix d} {f' : InternalMatrix d} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => trace (f t)) (trace f') 0 := by
  let φ : InternalMatrix d →L[ℝ] ℂ :=
    ((Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  exact φ.hasFDerivAt.comp_hasDerivAt 0 hf

theorem alongOfRule (U : PairMatrix d N) (f : PairMatrix d N → ℂ)
    (g : List Bool → PairMatrix d N → ℂ)
    (h0 : ∀ L, Valid L → f L = g [] L)
    (hg : ∀ L, Valid L → ∀ s l, HasDerivAt (fun t => g l (shifted L (U s) t)) (g (s::l) L) 0)
    (l : List Bool) (L : PairMatrix d N) (h : Valid L) :
    along U f l L = g l L := by
  induction l generalizing L with
  | nil => exact h0 L h
  | cons s l ih =>
    rw [along]
    apply HasDerivAt.deriv
    apply (hg L h s l).congr_of_eventuallyEq
    filter_upwards [validNear L h (U s)] with t ht using ih _ ht

#print axioms valueD
end PolynomialWigner.Paper45
