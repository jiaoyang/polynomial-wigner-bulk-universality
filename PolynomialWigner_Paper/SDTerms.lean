import PolynomialWigner_Paper.CorrectedUniform
import PolynomialWigner_Paper.DiagonalSD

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


variable {n : ℕ}

def diagAt (P : Pencil k d) (W : WignerInput k β Ω μ) (E : ℝ) (b : BoundaryData d)
    (N : ℕ) (w : ℂ) (v : Fin n → ℂ) (ω : Ω) :=
  diagSD W P (guardedSpectralParameter N E b.sigma w) (b.sigma:ℂ)
    (fun j => microscopicScalarTrace d N E b.sigma (b.U 0 0).re (v j)) (fun i => W.X N i ω)

def sdAt (P : Pencil k d) (hp : SelfAdjointPolynomial p) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (N : ℕ) (w : ℂ) (v : Fin n → ℂ) (ω : Ω) :=
  let X := fun i => W.X N i ω
  let x := eigen hp X (W.hermitian N · ω)
  let z := spectralParameter N E b.sigma w
  scalarLoopExpression β (trace (quad P z (P.resolventMean z X))) (transTerm P X z)
    (fun j => 2/β.value * pairTerm P X b.sigma z (spectralParameter N E b.sigma (v j)))
    (fun j => scalar x E b (v j))

theorem pairFactor (P : Pencil k d) (β : Beta) (σ : ℂ)
    (G H : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    P.scalarInteraction β σ G H = 2/β.value * P.scalarInteraction .two σ G H := by
  cases β <;> simp only [Pencil.scalarInteraction,Beta.value,div_eq_mul_inv,_root_.mul_inv_rev] <;> ring

omit [IsProbabilityMeasure μ] in
include S in
theorem sdIdentity (hn : 0 < N) (w : ℂ) (hw : w.im ≠ 0) (v : Fin n → ℂ)
    (hv : ∀ j, (v j).im ≠ 0) (ω : Ω) :
    rawSD P W E b N w v ω = sdAt P hp W E b N w v ω + diagAt P W E b N w v ω := by
  let X := fun i => W.X N i ω
  let hX := (W.hermitian N · ω)
  let T := fun j => microscopicScalarTrace (Fintype.card κ) N E b.sigma (b.U 0 0).re (v j)
  let ζ := guardedSpectralParameter N E b.sigma w
  have ht (j) : (T j).matrixValue P X = scalar (eigen hp X hX) E b (v j) :=
    microscopicScalarTrace_matrixValue P p hp (S.realizes hp) X hX _ _ _ _ hn.ne' (sigmaPos b).ne' (hv j)
  have hz (j) : (T j).z = spectralParameter N E b.sigma (v j) :=
    guardedSpectralParameter_eq _ _ _ _ hn.ne' (sigmaPos b).ne' (hv j)
  change W.correctedScalarLoopExpression P ζ (b.sigma:ℂ) T X = _ + diagSD W P ζ (b.sigma:ℂ) T X
  unfold WignerInput.correctedScalarLoopExpression
  dsimp only
  apply congrArg (· + diagSD W P ζ (b.sigma:ℂ) T X)
  have hζ : ζ = spectralParameter N E b.sigma w :=
    guardedSpectralParameter_eq _ _ _ _ hn.ne' (sigmaPos b).ne' hw
  simp only [ht,hz,hζ,sdAt,transTerm,pairTerm,quad,defect,trace_add,trace_sub,trace_one,
    Fintype.card_fin,Nat.cast_add,Nat.cast_one,quadraticDefect,Pencil.resolventMean]
  congr 1
  funext j
  exact pairFactor _ _ _ _ _

omit [IsProbabilityMeasure μ] in
include S hp in
theorem rawMeasurable (w : ℂ) (v : Fin n → ℂ) :
    Measurable (rawSD P W E b N w v) ∧ Measurable (diagAt P W E b N w v) := by
  let T := fun j => microscopicScalarTrace (Fintype.card κ) N E b.sigma (b.U 0 0).re (v j)
  let ζ := guardedSpectralParameter N E b.sigma w
  have hz : ζ.im ≠ 0 := guardedSpectralParameter_im_ne _ _ _ _
  have h := (W.continuous_correctedScalarLoopExpression P p (S.realizes hp) ζ b.sigma hz T
    (N:=N)).measurable.comp (W.measurable_entryTuple N)
  have g := (continuousDiag W P p (S.realizes hp) ζ b.sigma hz T
    (N:=N)).measurable.comp (W.measurable_entryTuple N)
  simpa only [Function.comp_def,W.hermitianMatricesFromEntries_entryTuple] using And.intro h g

#print axioms sdIdentity
end PolynomialWigner.Paper45
