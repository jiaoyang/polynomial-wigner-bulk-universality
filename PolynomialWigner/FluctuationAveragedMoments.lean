import PolynomialWigner.FluctuationJointMoments
import PolynomialWigner.LinearMomentExpansion

/-! Even moments of the actual averaged centered inverse-diagonal source.
The gain over a single row is proved by singleton expansion, Hölder, and
label counting, with arbitrary conjugate marks handled exactly. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner.FluctuationWord
variable {k d N : ℕ}
set_option maxHeartbeats 1000000

def centeredInverseEntry (ν : EntryIndex k (N+1) → Measure ℂ)
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ) (i : Fin (N+1)) :=
  centeredFactor ν P z φ (initialFactor i false)

def averagedCenteredInverseEntry (ν : EntryIndex k (N+1) → Measure ℂ)
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (x : EntryIndex k (N+1) → ℂ) : ℂ :=
  (∑i,centeredInverseEntry ν P z φ i x)/(N+1:ℂ)

theorem centeredFactor_initial_mark
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (i : Fin (N+1)) (b : Bool) (x : EntryIndex k (N+1) → ℂ) :
    centeredFactor ν P z φ (initialFactor i b) x=
      conjugateChoice b (centeredInverseEntry ν P z φ i x) := by
  cases b
  · rfl
  · change blockCentered ν (incidentEntries i)
        (fun y=>star (rawFactor P z φ (initialFactor i false) y)) x=
      star (blockCentered ν (incidentEntries i) (rawFactor P z φ (initialFactor i false)) x)
    exact congrFun (blockCentered_conj ν _ _) x

theorem initialBundle_eval_eq_mixedWord
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    {n : ℕ} (f : Fin n → Fin (N+1)) (ε : Fin n → Bool)
    (x : EntryIndex k (N+1) → ℂ) :
    evalBundle (fun g=>centeredFactor ν P z φ g x) (initialBundle f ε)=
      mixedWord f ε (fun i=>centeredInverseEntry ν P z φ i x) := by
  simp only [evalBundle,initialBundle,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    centeredFactor_initial_mark,mixedWord]

theorem averagedCenteredInverseEntry_even_integrable
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (hraw : ∀f : Factor (Fin (N+1)),f.Valid →
      AllNormMoments (Measure.pi ν) (rawFactor P z φ f)) (q : ℕ) :
    Integrable (fun x=>‖averagedCenteredInverseEntry ν P z φ x‖^(q+q)) (Measure.pi ν) := by
  have hm (f : Fin (q+q) → Fin (N+1)) :
      Integrable (fun x=>mixedWord f (evenMomentMarks q)
        (fun i=>centeredInverseEntry ν P z φ i x)) (Measure.pi ν) := by
    simp_rw [←initialBundle_eval_eq_mixedWord ν P z φ f (evenMomentMarks q)]
    exact integrable_list_complex_product (Measure.pi ν) (initialBundle f (evenMomentMarks q)) _
      (fun g hg=>centeredFactor_allNormMoments ν P z φ g
        (hraw g (fun b hb=>(initialBundle_supported f (evenMomentMarks q) g hg b hb).1)))
  have hs := integrable_finset_sum Finset.univ (fun f _=>hm f)
  simp_rw [←norm_even_pow_eq_sum_mixedWord] at hs
  have hr : Integrable (fun x=>‖∑i,centeredInverseEntry ν P z φ i x‖^(q+q))
      (Measure.pi ν) := by simpa only [Complex.ofReal_re] using hs.re
  have he (x) : ‖averagedCenteredInverseEntry ν P z φ x‖^(q+q)=
      ‖∑i,centeredInverseEntry ν P z φ i x‖^(q+q)/(N+1:ℝ)^(q+q) := by
    simp only [averagedCenteredInverseEntry,norm_div,div_pow]
    rw [show (N+1:ℂ)=((N+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
    push_cast
    rfl
  simp_rw [he]
  exact hr.div_const _

/-- Fluctuation averaging for one scalar entry: the `2q`-th moment of the
row average has scale `ψ^(4q)`, derived from individual word moments.
All constants depend only on the fixed moment order and the word budget. -/
theorem actual_averaged_inverse_entry_even_moment
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) {p : NCPolynomial k} (hP : P.Realizes p)
    (z : ℂ) (hz : z.im≠0) (φ : InternalMatrix d →+ ℂ)
    (hraw : ∀f : Factor (Fin (N+1)),f.Valid →
      AllNormMoments (Measure.pi ν) (rawFactor P z φ f))
    (q : ℕ) (hq : 0<q) (B ψ : ℝ) (hB : 0<B) (hψ : 0<ψ) (hψ₁ : ψ≤1)
    (hlower : 1≤(N+1:ℝ)*ψ^2)
    (hfactor : ∀(U : Finset (Fin (N+1))) (g : Factor (Fin (N+1))),U.card≤q+q →
      (∀b∈g.word,b.Valid ∧ b.Supported U g.root) → PrimitiveAtZero g →
      g.word.length≤5*(q+q) →
      (∫x,‖centeredFactor ν P z φ g x‖^(q+q) ∂Measure.pi ν)≤
        (B*ψ^g.degree)^(q+q)) :
    (∫x,‖averagedCenteredInverseEntry ν P z φ x‖^(q+q) ∂Measure.pi ν)≤
      (q+q+1:ℝ)*(q+q:ℝ)^(q+q)*((5*(q+q)+1:ℝ)^(q+q)*B^(q+q))*ψ^(2*(q+q)) := by
  let Y := centeredInverseEntry ν P z φ
  let n := q+q
  have hn : 0<n := by dsimp [n]; omega
  have hm (f : Fin n → Fin (N+1)) :
      Integrable (fun x=>mixedWord f (evenMomentMarks q) (fun i=>Y i x)) (Measure.pi ν) := by
    dsimp only [Y]
    simp_rw [←initialBundle_eval_eq_mixedWord ν P z φ f (evenMomentMarks q)]
    exact integrable_list_complex_product (Measure.pi ν) (initialBundle f (evenMomentMarks q)) _
      (fun g hg=>centeredFactor_allNormMoments ν P z φ g
        (hraw g (fun b hb=>(initialBundle_supported f (evenMomentMarks q) g hg b hb).1)))
  have hj (f : Fin n → Fin (N+1)) :
      ‖∫x,mixedWord f (evenMomentMarks q) (fun i=>Y i x) ∂Measure.pi ν‖≤
        ((5*n+1:ℝ)^n*B^n)*ψ^(n+(singletonLabels f).card) := by
    have h := actual_initial_joint_moment_singleton_gain ν P hP z hz φ hraw hn f
      (evenMomentMarks q) B ψ hB hψ hψ₁ hfactor
    simpa only [bundleExpectation,initialBundle_eval_eq_mixedWord,Y] using h
  have he : ((∫x,‖∑i,Y i x‖^n ∂Measure.pi ν:ℝ):ℂ)=
      ∑f:Fin n→Fin (N+1),∫x,mixedWord f (evenMomentMarks q) (fun i=>Y i x) ∂Measure.pi ν := by
    rw [←integral_complex_ofReal]
    simp_rw [show n=q+q from rfl,norm_even_pow_eq_sum_mixedWord]
    exact integral_finset_sum _ (fun f _=>hm f)
  have hsum : (∫x,‖∑i,Y i x‖^n ∂Measure.pi ν)≤
      (n+1:ℝ)*(n:ℝ)^n*((5*n+1:ℝ)^n*B^n)*(N+1:ℝ)^n*ψ^(2*n) := by
    calc
      _ = ‖((∫x,‖∑i,Y i x‖^n ∂Measure.pi ν:ℝ):ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
          (integral_nonneg (fun _=>pow_nonneg (norm_nonneg _) _))]
      _ ≤ ∑f:Fin n→Fin (N+1),‖∫x,mixedWord f (evenMomentMarks q) (fun i=>Y i x) ∂Measure.pi ν‖ := by
        rw [he]
        exact norm_sum_le _ _
      _ ≤ _ := by
        simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
          sum_singleton_gain_le n ψ hψ.le hψ₁ (by simpa using hlower)
            _ ((5*n+1:ℝ)^n*B^n) (by positivity) hj
  have hnorm (x) : ‖averagedCenteredInverseEntry ν P z φ x‖^n=
      ‖∑i,Y i x‖^n/(N+1:ℝ)^n := by
    simp only [averagedCenteredInverseEntry,norm_div,div_pow,Y]
    rw [show (N+1:ℂ)=((N+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
    push_cast
    rfl
  change (∫x,‖averagedCenteredInverseEntry ν P z φ x‖^n ∂Measure.pi ν)≤_
  simp_rw [hnorm]
  rw [integral_div]
  apply (div_le_iff₀ (pow_pos (by positivity : (0:ℝ)<N+1) n)).mpr
  convert hsum using 1 <;> dsimp [n] <;> push_cast <;> ring

end PolynomialWigner.FluctuationWord
