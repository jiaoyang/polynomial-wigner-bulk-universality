import PolynomialWigner_Paper.CorrectionPoint

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000


include hr in
/-- Proposition 6.9, simultaneously with the 6.5 and 6.7 bounds for
the same spectral parameters, using the measurable error from 5.2. -/
theorem corrections (hreal : β = .one → RealCoefficients p)
    (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0)
    {ξ : ℝ} (hx : 0 < ξ) (hx' : ξ < 1/10) :
    ∃ R C M L H K : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < M ∧ 0 < L ∧
    ∃ G, HighProbability μ G ∧ ∀ᶠ N in atTop, ∀ ω ∈ G N,
      let X := fun i => W.X N i ω
      let hX := (W.hermitian N · ω)
      Micro hp P E b T ξ R C M L X hX ∧ Reduced S hp W E b T ξ H N ω ∧
      Corrected P β X (eigen hp X hX) E b T
        (K*corrRate N ξ (actualError S hp W E b.P N ω)) := by
  obtain ⟨_,R,C,M,L,_,_,B,hR,hC,hM,hL,_,_,_,G,hG,h⟩ :=
    quadraticReduction S hp W E hr T ht hoff hx hx'
  obtain ⟨J,hJ,hg⟩ := globalOverlaps S R
  obtain ⟨D,hD,hd⟩ := spectralCorrections S hp hreal R
  refine ⟨R,C,M,L,quadraticCost P E b C M B,correctionPrice P b D C M J ξ,
    hR,hC,hM,hL,G,hG,?_⟩
  filter_upwards [h,refClose] with N hh hn ω hω
  intro X hX
  obtain ⟨p1,p2⟩ := hh ω hω
  have a := p1.1
  letI : NeZero N := ⟨a.pos.ne'⟩
  obtain ⟨U,hu,_,hb⟩ := hd N X hX
    (fun h i u v => Complex.conj_eq_iff_im.mpr (W.real_entries h N i ω u v)) a.coeff
  have he := a.correction hC hM hx hx' hn hD hJ (hg N X a.coeff U hu.left)
    (hb E b T ξ C M L hx hC hM a)
  dsimp only at he
  have heq := basisWindow S X hp hX hu a.pos E b
  change win (eigen hp (fun i => W.X N i ω) (W.hermitian N · ω)) E b (S.schurLift X * U) = _ at heq
  rw [heq] at he
  exact ⟨a,p2,he⟩

#print axioms corrections
end PolynomialWigner.Paper45
