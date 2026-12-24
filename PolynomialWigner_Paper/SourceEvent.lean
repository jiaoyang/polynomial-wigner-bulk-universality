import PolynomialWigner_Paper.GridTransfer

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E r γ C : ℝ}
set_option maxHeartbeats 1500000

theorem pairVariation {P : Pencil k d} {p : NCPolynomial k} (hp : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ a, (X a)ᴴ = X a)
    (hn : 0 < N) (hg : 0 < γ)
    (h : ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ i, Point (invs (pencils P z w X) i) (height z w) C)
    {z w u v : ℂ} (ha : Pair E r 1 γ N z w) (hb : Pair E r 1 γ N u v)
    (hz : ‖z-u‖ ≤ 3*spacing N) (hw : ‖w-v‖ ≤ 3*spacing N)
    (A : InternalMatrix d) (hA : ‖A‖ ≤ 1) :
    Variation N 3 (sourceCost P C (spectralCap P E r 1)) (source P X z w A) (source P X u v A) := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu (t : ℂ) (ht : t.im ≠ 0) : IsUnit (P.evaluate t X) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hp N _ _ hX ht).1)
  have h1 := heightScale hn hg.le ha.2.2.2.2.1
  have h2 := heightScale hn hg.le hb.2.2.2.2.1
  exact sourceVariation X (hu z ha.2.2.1) (hu u hb.2.2.1)
    (inverseVariation hp X hX ha.2.2.1 hb.2.2.1 (h z w ha false) (h u v hb false) h1 h2 hz)
    (inverseVariation hp X hX ha.2.2.2.1 hb.2.2.2.1 (h z w ha true) (h u v hb true) h1 h2 hw)
    (constantVariationP P hn' (constantCap P 1 z ha.2.1 ha.2.2.2.2.2.1)
      (constantCap P 1 u hb.2.1 hb.2.2.2.2.2.1) hz) hn' A hA

theorem sourceEvent [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ)
    (hr : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ γ ε : ℝ, 0 < γ → γ ≤ 1 → 0 < ε →
    ∃ G : ℕ → Set Ω, HighProbability μ G ∧ ∀ N, 0 < N → ∀ ω ∈ G N,
      ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A, ‖A‖ ≤ 1 →
        ‖source P (fun a => W.X N a ω) z w A‖ ≤ K * (N:ℝ)^ε * psi N (height z w) := by
  obtain ⟨t,ht,hg⟩ := gridEvent W S hp E hr
  obtain ⟨u,C,hu,_,h⟩ := pairEvent S hp W E hr
  let r := min 1 (min t u)
  have hr' : 0 < r := lt_min one_pos (lt_min ht hu)
  have ht' : r ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hu' : r ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  have hk : 0 ≤ meshCost P E r C := by
    have := dimC_pos (d:=Fintype.card κ)
    have := blockConstant_nonneg (d:=Fintype.card κ)
    unfold meshCost
    positivity
  refine ⟨r,meshCost P E r C,hr',hk,?_⟩
  intro γ ε hγ hγ' hε
  obtain ⟨G,hG,hgrid⟩ := hg r hr' ht' γ ε hγ hγ' hε
  obtain ⟨H,hH,hpt⟩ := h γ hγ hγ'
  refine ⟨_,hG.inter hH,?_⟩
  rintro N hn ω ⟨hω,hω'⟩ z w hz A ha
  obtain ⟨i,hi,hj,he⟩ := meshCover hn (min_le_left _ _) hγ.le hγ' hz
  have hm := meshValid (E:=E) hn hr' hγ' i
  let X := fun a => W.X N a ω
  have h0 (z w) (hh : Pair E r 1 γ N z w) :
      ∀ i, Point (invs (pencils P z w X) i) (height z w) C := by
    have ht := hpt N ω hω' z w (hh.weaken hu' le_rfl)
    rw [input,W.hermitianMatricesFromEntries_entryTuple] at ht
    exact ht
  exact transferBound hn hz.heightPos hz.heightLe hm.heightPos he hε
    (pairVariation (S.realizes hp) X (W.hermitian N · ω) hn hγ h0 hz hm hi hj A ha)
    (gridSource W (S.realizes hp) hn _ _ hm.2.2.1 hm.2.2.2.1 ε ω (hgrid N hn ω hω i) _ ha)

#print axioms sourceEvent
end PolynomialWigner.Paper45
