import PolynomialWigner.HigherTraceJetIdentity
import PolynomialWigner.ThreeResolventSquareSums

/-! All genuine positive-order trace derivatives have the three-block cut form. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace TwoResolventTraceData
variable {k d N : ℕ} (T : TwoResolventTraceData d) (P : Pencil k d)

/-- The two cyclic orders of spectral arguments after the initial cut. -/
def cutSpectral (v : Bool) (i : Fin 3) : ℂ :=
  if i = 1 then (if v then T.zs else T.zt) else (if v then T.zt else T.zs)

def cutLeft (v : Bool) : InternalMatrix d := if v then T.Bb else T.Ba
def cutRight (v : Bool) : InternalMatrix d := if v then T.Ba else T.Bb

theorem cutSpectral_im_ne (v : Bool) (i : Fin 3) : (T.cutSpectral v i).im ≠ 0 := by
  unfold cutSpectral
  split <;> cases v <;> first | exact T.hs | exact T.ht

/-- One of the two actual cyclic words, with every later physical cut inserted. -/
def higherTraceCutWord (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (a : EntryIndex k N) (q : ℕ × ℕ) (v : Bool) : Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  let G := fun i => P.physicalResolvent (T.cutSpectral v i) X
  ThreeResolventWord.eval G
    (fun b => if b then G 1*physicalLift (T.cutRight v)*G 2 else G 0*physicalLift (T.cutLeft v)*G 1)
    (G 0*physicalLift (T.cutLeft v)*G 1*physicalLift (T.cutRight v)*G 2)
    (fun c => physicalEntryDirection P.K a c) (ThreeResolventWord.mixedTriple q)

/-- Positive-order derivatives of the original normalized trace are the
sum of two genuine three-resolvent cut words, at every mixed order. -/
theorem jet_higher_trace_cut (p : NCPolynomial k) (hP : P.Realizes p)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (x : ℂ) (b : Bool) (q : ℕ × ℕ) :
    ((T.jet P p hP a y).shift (if b then (0,1) else (1,0))).value q x.re x.im =
      (N : ℂ)⁻¹*internalTraceFunctional d (Matrix.trace (physicalEntryDirection P.K a b *
        (T.higherTraceCutWord P (hermitianMatricesFromEntries (replaceEntry a x y)) a q false+
         T.higherTraceCutWord P (hermitianMatricesFromEntries (replaceEntry a x y)) a q true))) := by
  let L := fun v i => P.evaluate (T.cutSpectral v i) (hermitianMatricesFromEntries (replaceEntry a 0 y))
  let A : Bool → Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ := fun v => physicalBlocks.symm (physicalLift (T.cutLeft v))
  let B : Bool → Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ := fun v => physicalBlocks.symm (physicalLift (T.cutRight v))
  let U := fun c : Bool => P.entryLinearPart (if c then hermitianImaginaryDirection a else hermitianRealDirection a)
  let φ := physicalWordFunctional (normalizedPhysicalTraceFunctional N (internalTraceFunctional d))
    (physicalEntryDirection P.K a b)
  have hu : ∀ (v : Bool) (s t : ℝ) i, IsUnit (L v i-s•U false-t•U true) := by
    intro v s t i
    have hh := P.evaluate_hermitianReplaceEntry_isUnit p hP (T.cutSpectral v i)
      (T.cutSpectral_im_ne v i) a (⟨s,t⟩ : ℂ) y
    rw [P.evaluate_hermitianReplaceEntry (T.cutSpectral v i) a (⟨s,t⟩ : ℂ) y] at hh
    exact hh
  have hg (v : Bool) (i : Fin 3) (w : ℂ) : ThreeResolventWord.inverseTriple (L v) U i w.re w.im =
      (P.evaluate (T.cutSpectral v i) (hermitianMatricesFromEntries (replaceEntry a w y)))⁻¹ := by
    rw [P.evaluate_hermitianReplaceEntry (T.cutSpectral v i) a w y]
    simp only [ThreeResolventWord.inverseTriple,L,U,Bool.false_eq_true,if_false,if_true,
      Matrix.nonsing_inv_eq_ringInverse]
  have hg' (v : Bool) (i : Fin 3) (s t : ℝ) : ThreeResolventWord.inverseTriple (L v) U i s t =
      (P.evaluate (T.cutSpectral v i) (hermitianMatricesFromEntries (replaceEntry a (⟨s,t⟩ : ℂ) y)))⁻¹ :=
    hg v i (⟨s,t⟩ : ℂ)
  have hzero : ∀ s t, ((T.jet P p hP a y).shift (if b then (0,1) else (1,0))).value (0,0) s t =
      φ (ThreeResolventWord.tripleValue (L false) (A false) (B false) U s t+
        ThreeResolventWord.tripleValue (L true) (A true) (B true) U s t) := by
    intro s t
    have hh := T.jet_first_trace_cut P p hP a y (⟨s,t⟩ : ℂ) b
    simp only [BivariateSmoothJet.shift,Nat.add_zero]
    rw [hh]
    change _ = φ (ThreeResolventWord.tripleValue (L false) (A false) (B false) U
      (⟨s,t⟩ : ℂ).re (⟨s,t⟩ : ℂ).im+
      ThreeResolventWord.tripleValue (L true) (A true) (B true) U (⟨s,t⟩ : ℂ).re (⟨s,t⟩ : ℂ).im)
    simp only [φ,physicalWordFunctional_apply,normalizedPhysicalTraceFunctional_apply,
      ThreeResolventWord.tripleValue,hg',map_add,map_mul,A,B,AlgEquiv.apply_symm_apply,
      firstTraceCut,Pencil.physicalTwoResolvent,Pencil.physicalResolvent,cutSpectral,cutLeft,cutRight,
      Bool.false_eq_true,if_false,if_true]
    norm_num
    simp only [mul_assoc,mul_add,Matrix.trace_add,map_add,show (2 : Fin 3) ≠ 1 by decide,if_false]
  rw [ThreeResolventWord.inverse_pencil_sum_jet_eq_supported L A B U hu φ _ hzero q x.re x.im]
  have hU (c : Bool) : physicalBlocks (U c) = physicalEntryDirection P.K a c := by
    cases c
    · exact P.physicalBlocks_hermitianRealDirection a
    · exact P.physicalBlocks_hermitianImaginaryDirection a
  simp only [φ,physicalWordFunctional_apply,normalizedPhysicalTraceFunctional_apply,map_add,
    ThreeResolventWord.map_eval_algEquiv physicalBlocks,ThreeResolventWord.tripleValue,
    ThreeResolventWord.pairTriple,hg,map_mul,A,B,AlgEquiv.apply_symm_apply,hU,higherTraceCutWord,
    Pencil.physicalResolvent,apply_ite,mul_add,Matrix.trace_add,map_mul,AlgEquiv.apply_symm_apply]

end TwoResolventTraceData
end PolynomialWigner
