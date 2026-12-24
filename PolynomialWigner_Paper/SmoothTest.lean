import PolynomialWigner_Paper.SmoothAlong

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {d N k : ℕ} (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1000000

theorem smoothSingle (s : Bool) :
    ContDiffOn ℂ ⊤ (fun L => singleBlock (invs L) s) (openPairs d N) := by
  let φ : Full d N →L[ℂ] Blocks d N := physicalBlocks.toLinearMap.toContinuousLinearMap
  intro L h
  obtain ⟨u,hu⟩ := h s
  have hi := contDiffAt_ringInverse (𝕜:=ℂ) (n:=⊤) u
  rw [hu] at hi
  have he : ContDiff ℂ ⊤ (fun T : PairMatrix d N => T s) :=
    (ContinuousLinearMap.proj s : PairMatrix d N →L[ℂ] Full d N).contDiff
  simp only [singleBlock,invs,Matrix.nonsing_inv_eq_ringInverse]
  exact (φ.contDiff.contDiffAt.comp L (hi.comp L he.contDiffAt)).contDiffWithinAt

theorem smoothPairBlock :
    ContDiffOn ℂ ⊤ (fun L => pairBlock (invs L) A) (openPairs d N) :=
  ((smoothSingle false).mul contDiffOn_const).mul (smoothSingle true)

theorem smoothMean {g : PairMatrix d N → Blocks d N}
    (h : ContDiffOn ℂ ⊤ g (openPairs d N)) :
    ContDiffOn ℂ ⊤ (fun L => mean (g L)) (openPairs d N) :=
  ((N:ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℂ (InternalMatrix d)).toContinuousLinearMap.contDiff.comp_contDiffOn h

theorem smoothTrace {g : PairMatrix d N → InternalMatrix d}
    (h : ContDiffOn ℂ ⊤ g (openPairs d N)) :
    SmoothPair ℂ (fun L => trace (g L)) :=
  (Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ).toContinuousLinearMap.contDiff.comp_contDiffOn h

theorem smoothCross {g u : PairMatrix d N → InternalMatrix d}
    (h : ContDiffOn ℂ ⊤ g (openPairs d N)) (i : ContDiffOn ℂ ⊤ u (openPairs d N)) :
    SmoothPair ℂ (fun L => cross P B (g L) (u L)) :=
  smoothTrace (((varianceMap P.K).toContinuousLinearMap.contDiff.comp_contDiffOn h).mul
    (i.mul contDiffOn_const))

theorem smoothY : SmoothPair ℂ (fluctuation (N:=N) P z A B) := by
  have g := smoothMean (smoothSingle (d:=d) (N:=N) false)
  have h := smoothMean (smoothSingle (d:=d) (N:=N) true)
  have y := smoothMean (smoothPairBlock (N:=N) A)
  exact (((smoothTrace (y.mul (contDiffOn_const (c:=B*P.constant z)))).sub
    (smoothTrace (h.mul (contDiffOn_const (c:=B*A))))).sub (smoothCross P B g y)).sub
      (smoothCross P B y h)

theorem smoothP (D : Blocks d N) : SmoothPair ℂ (entryTest A B D) :=
  smoothTrace (smoothMean (((contDiffOn_const (c:=D)).mul
    (smoothPairBlock A)).mul (contDiffOn_const (c:=physicalLift B))))

def productTest (D : Blocks d N) (m n : ℕ) (L : PairMatrix d N) :=
  entryTest A B D L * fluctuation P z A B L ^ m * star (fluctuation P z A B L) ^ n

theorem smoothProduct (D : Blocks d N) (m n : ℕ) :
    SmoothPair ℝ (productTest P z A B D m n) := by
  have h := (smoothY (N:=N) P z A B).restrict_scalars ℝ
  have hs : SmoothPair ℝ (fun L : PairMatrix d N => star (fluctuation P z A B L)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn h
  exact (((smoothP A B D).restrict_scalars ℝ).mul (h.pow m)).mul (hs.pow n)

#print axioms smoothProduct
end PolynomialWigner.Paper45
