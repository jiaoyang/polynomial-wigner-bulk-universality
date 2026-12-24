import PolynomialWigner_Paper.ProfilePoint

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

def Profile (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (T : Set ℂ) (ξ A B Y : ℝ) : Prop :=
  ∀ w ∈ T, let z := spectralParameter N E b.sigma w
    let s := scalar x E b w
    let U := xi b (P.resolventMean z X) s
    U 0 0 = 0 ∧ ‖U‖ ≤ A*(Real.sqrt Y*(1+Real.sqrt ‖s‖)+tenth N) ∧
      A*(Real.sqrt Y*(1+Real.sqrt ‖s‖)+tenth N) ≤ B*((N:ℝ)^(ξ/2)*Real.sqrt Y+tenth N)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Q : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k}

def Profiles (S : Q.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (T : Set ℂ) (ξ R C M L J A B : ℝ) (N : ℕ) (ω : Ω) : Prop :=
  let X := fun i => W.X N i ω
  let hX := (W.hermitian N · ω)
  Micro hp Q E b T ξ R C M L X hX ∧ GlobalBounds (S.overlapEigenvectors hp X hX) J ∧
    Profile Q X (eigen hp X hX) E b T ξ A B (actualError S hp W E b.P N ω)

theorem scalarCostPos (b : BoundaryData d) {M : ℝ} (hm : 0 < M) (hc : 1 ≤ C) :
    0 ≤ scalarCost b (descentCost d M C) := by
  have := sigmaPos b
  have := zero_le_one.trans hc
  have := blockConstant_nonneg (d:=d)
  unfold scalarCost descentCost
  positivity

theorem descentPos (d : ℕ) {M : ℝ} (hm : 0 < M) (hc : 1 ≤ C) :
    0 ≤ descentCost d M C := mul_nonneg blockConstant_nonneg (mul_nonneg hm.le (zero_le_one.trans hc))

variable [IsProbabilityMeasure μ] (S : Q.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)

include hr in
theorem profile (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0)
    {ξ : ℝ} (hx : 0 < ξ) (hx' : ξ < 1/10) :
    ∃ R C M L J A B : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < M ∧ 0 < L ∧ 0 < J ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∃ G, HighProbability μ G ∧ ∀ᶠ N in atTop, ∀ ω ∈ G N,
      Profiles S hp W E b T ξ R C M L J A B N ω := by
  obtain ⟨_,_,R,C,M,L,hR,hC,hM,hL,⟨G,hG,h⟩,_⟩ := microBounds S hp W E hr T ht hoff hx hx'
  obtain ⟨J,hJ,hg⟩ := globalOverlaps S R
  let A := profileCost b (2*C+1) M J L
  let H := scalarCost b (descentCost (Fintype.card κ) M C)
  have hA : 0 ≤ A := by
    have := sigmaPos b
    have := zero_le_one.trans hC
    unfold A profileCost
    positivity
  refine ⟨R,C,M,L,J,A,A*(1+Real.sqrt H),hR,hC,hM,hL,hJ,hA,by positivity,G,hG,?_⟩
  filter_upwards [refClose] with N hh ω hω
  have a := h N ω hω
  letI : NeZero N := ⟨a.pos.ne'⟩
  let X := fun i => W.X N i ω
  let hX := (W.hermitian N · ω)
  have glob : GlobalBounds (S.overlapEigenvectors hp X hX) J :=
    hg N X a.coeff _ (unitary.coe_star_mul_self
      (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvectorUnitary)
  refine ⟨a,glob,?_⟩
  intro w hw
  exact ⟨xiZero hp (S.realizes hp) X hX a.pos (a.near w hw).off,
    a.pointProfile S hx' hh hC hM hL hJ glob hw,
    profileWeaken hA (scalarCostPos b hM hC) (Real.sqrt_nonneg _) a.pos hx (a.stieltjes w hw)⟩

#print axioms profile
end PolynomialWigner.Paper45
