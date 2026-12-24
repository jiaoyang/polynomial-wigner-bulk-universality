import PolynomialWigner_Paper.LeadingGrowth
import PolynomialWigner_Paper.Higher

noncomputable section
open Filter MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E)
set_option maxHeartbeats 1500000

theorem Pair.weaken {E r r' t t' γ : ℝ} {z w : ℂ} (h : Pair E r t γ N z w)
    (hr : r ≤ r') (ht : t ≤ t') : Pair E r' t' γ N z w :=
  ⟨h.1,h.2.1.trans hr,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1.trans ht,
    h.2.2.2.2.2.2.trans ht⟩

def weightedMean (P : Pencil k d) (N : ℕ) (z w : ℂ) (A B : InternalMatrix d) (m n : ℕ) :=
  ∫ ω, Yobs W P N z w A B ω * powers m n (Yobs W P N z w A B ω) ∂μ

def leadMean (P : Pencil k d) (N : ℕ) (z w : ℂ) (A B : InternalMatrix d) (m n : ℕ) :=
  ∫ ω, leadingAt W P z w A B N m n ω ∂μ

include hr in
theorem momentIdentity :
    ∃ r : ℝ, 0 < r ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ M : ℝ, ∀ m n D : ℕ,
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M →
      Integrable (leadingAt W P z w A B N m n) μ ∧
      ‖weightedMean W P N z w A B m n - leadMean W P N z w A B m n‖ ≤
        H * gainRate N (height z w) *
          (moment W P N z w A B (m+n) + psi N (height z w) ^ (m+n)) + 2*((N:ℝ)^D)⁻¹ := by
  obtain ⟨r,ha,h⟩ := higherBound S hp W E hr
  obtain ⟨t,hb,ht⟩ := entryRemainder S hp W E hr
  obtain ⟨V,hv,hv'⟩ := W.diagonalVarianceProfile_uniform_bound
  refine ⟨min r t,lt_min ha hb,?_⟩
  intro γ hg hg' M m n D
  let L := truncation (m+n) D
  have hL : 1 ≤ L := by unfold L truncation; omega
  let M' := spectralCap P E r M
  obtain ⟨H,hH,hh⟩ := h γ hg hg' M m n L
  obtain ⟨_,_,_,hrg⟩ := testsRough S hp M' L m n
  obtain ⟨_,_,_,hlg⟩ := leadingRough W S hp M' V hv hv' m n
  refine ⟨H,hH,?_⟩
  filter_upwards [hh D,ht γ hg hg' M m n D,eventually_gt_atTop 0] with N h1 h2 hn
  intro z w hz A B hA hB
  specialize h1 z w (hz.weaken (min_le_left _ _) le_rfl) A B hA hB
  specialize h2 z w (hz.weaken (min_le_right _ _) le_rfl) A B hA hB
  rcases hz with ⟨_,hz,hz0,hw0,hη,hz',hw'⟩
  have hc := constantCap P M z (hz.trans (min_le_left _ _)) hz'
  have hB' : ‖B‖ ≤ M' := hB.trans (le_max_left _ _)
  have hN := heightScale hn hg.le hη
  have hi := scaledMono W (leadingMeas W P z w A B (S.realizes hp) hz0 hw0 m n hn).aestronglyMeasurable
    (hlg N hn z w hN hz' hw' hc A B hA hB')
  obtain ⟨hi',he⟩ := integralLinear W (genuineTests P z w (S.realizes hp) hz0 hw0 A B m n) hn L hL
    (hrg N hn z w hN hz' hw' hc A B hA hB')
  refine ⟨hi,?_⟩
  have hd (ω) : Yobs W P N z w A B ω * powers m n (Yobs W P N z w A B ω) =
      linearPart W (tests P z w A B m n) (W.entryTuple N ω) + leadingAt W P z w A B N m n ω :=
    leadingIdentity W P z w A B (S.realizes hp) hz0 hw0 m n hn ω
  unfold weightedMean leadMean
  simp only [hd,integral_add hi' hi,add_sub_cancel_right,he]
  apply (norm_add_le _ _).trans
  apply (add_le_add h1 ((norm_sum_le _ _).trans h2)).trans_eq
  ring

#print axioms momentIdentity
end PolynomialWigner.Paper45
