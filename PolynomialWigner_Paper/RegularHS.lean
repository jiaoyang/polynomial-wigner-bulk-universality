import PolynomialWigner_Paper.Reflected
import PolynomialWigner_Paper.WardEnergy

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

def fullPair (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (z w : ℂ) (A : InternalMatrix d) :=
  (P.evaluate z X)⁻¹ * fullPhysicalLift A * (P.evaluate w X)⁻¹

structure Strong (D : DysonData P) (E r h γ C B x : ℝ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Prop extends Good D E r h γ C x X where
  hs : ∀ z w, Pair E r h γ N z w → ∀ A, Test D z.re A →
    entryEnergy (fullPair P X z w A) ≤
      B*x*(N:ℝ)/height z w ^2*(1+psi N (height z w))

theorem Strong.traceGram {B x : ℝ} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}
    (g : Strong D E r h γ C B x X) (a : Pair E r h γ N z w)
    {A : InternalMatrix d} (ha : Test D z.re A) :
    let Y := fullPair P X z w A
    (trace (Y*Yᴴ)).re / (N:ℝ) ≤ B*x/height z w ^2*(1+psi N (height z w)) := by
  dsimp only
  rw [← entryEnergy_eq_trace_gram,div_le_iff₀ (by exact_mod_cast g.pos : 0 < (N:ℝ))]
  exact (g.hs z w a A ha).trans_eq (by ring)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : Q.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)

theorem strengthen {D : DysonData Q} {X : Fin k → Matrix (Fin N) (Fin N) ℂ} {L x : ℝ}
    (g : Good D E r h γ C x X) (H : TwoPoint D E r h K) (hl : 0 < L) (hx : 1 ≤ x)
    (hX : ∀ i, (X i)ᴴ = X i) (hw : ∀ z : ℂ, z.im ≠ 0 → SchurIdentities S X z L) :
    Strong D E r h γ C (hsCost (Fintype.card κ) C L K) x X := by
  refine ⟨g,?_⟩
  intro z w a A ha
  have hg := g.points z w a
  have hz := hw z a.band.left
  have ht := hw w a.band.right
  obtain ⟨_,_,_,_,_,_,_,hi,_,_,_,h1,_⟩ := hz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h2⟩ := ht
  have hA : ‖fullPhysicalLift (n:=Fin N) A‖ ≤ 1 := (liftNorm _).trans ha.1
  have he := hg false
  exact (jointWard he (hg true) hA h1 h2 hl (min_le_left _ _) (min_le_right _ _)
    hi.2.1 (g.four H a hX ha)).trans (hsScale he.const hl H.positive hx he.pos he.small)

include hp S in
theorem regularHS {D : DysonData Q} (W : WignerInput k β Ω μ)
    {R : ℝ} (H : TwoPoint D E r h K) (J : Joint W D E r h C R) (hc : 1 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ γ ε : ℝ, 0 < γ → γ ≤ 1 → 0 < ε →
    ∃ G, HighProbability μ G ∧ ∀ᶠ N : ℕ in atTop, ∀ ω ∈ G N,
      Strong D E r h γ C B ((N:ℝ)^ε) (fun i => W.X N i ω) := by
  obtain ⟨L,hl,hw⟩ := schurIdentities S hp R
  refine ⟨hsCost (Fintype.card κ) C L K,?_,?_⟩
  · have := dimC_pos (d:=Fintype.card κ)
    have := H.positive
    have := zero_le_one.trans hc
    unfold hsCost
    positivity
  intro γ ε hg hg' he
  obtain ⟨G,hG,h⟩ := J γ ε hg hg' he
  refine ⟨G,hG,?_⟩
  filter_upwards [h] with N hn
  intro ω hω
  obtain ⟨ha,g⟩ := hn ω hω
  letI : NeZero N := ⟨g.pos.ne'⟩
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast g.pos
  exact strengthen S g H hl (Real.one_le_rpow hN he.le) (W.hermitian N · ω)
    (hw N _ (W.hermitian N · ω) ha)

#print axioms regularHS
#print axioms Strong.traceGram
end PolynomialWigner.Paper45
