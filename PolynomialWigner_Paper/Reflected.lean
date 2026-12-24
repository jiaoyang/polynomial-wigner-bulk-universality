import PolynomialWigner_Paper.TwoLaw

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 400000

theorem TwoPoint.solve (H : TwoPoint D E r h K) (a : InBand E r h z w)
    (A : InternalMatrix d) : ∃ T, IsSolution D z w A T :=
  (H.valid.2.2.2.2 z w a.re a.interval a.left a.right a.small₁ a.small₂).2 (D.M z*A*D.M w)

theorem TwoPoint.regularNorm (H : TwoPoint D E r h K) (a : InBand E r h z w)
    {A T : InternalMatrix d} (ha : Test D z.re A) (ht : IsSolution D z w A T) :
    ‖T‖ ≤ K :=
  (H.regular z w a A T ha.2 ht).trans (mul_le_of_le_one_right H.positive.le ha.1)

theorem Good.regularBound {x : ℝ} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}
    (g : Good D E r h γ C x X) (H : TwoPoint D E r h K) (a : Pair E r h γ N z w)
    {A : InternalMatrix d} (ha : Test D z.re A) :
    ‖mean (P.physicalTwoResolvent z w X A)‖ ≤ K + x*psi N (height z w) := by
  obtain ⟨T,ht⟩ := H.solve a.band A
  conv_lhs => rw [← sub_add_cancel (mean (P.physicalTwoResolvent z w X A)) T]
  exact (norm_add_le _ T).trans
    ((add_le_add (g.second z w a A T ha.1 ht) (H.regularNorm a.band ha ht)).trans_eq (add_comm _ _))

theorem fullPairTrace (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (z w : ℂ) (A B : InternalMatrix d) :
    (N:ℂ)⁻¹*trace ((P.evaluate z X)⁻¹*fullPhysicalLift A*(P.evaluate w X)⁻¹*fullPhysicalLift B) =
      trace (mean (P.physicalTwoResolvent z w X A)*B) := by
  rw [← trace_physicalBlockMean]
  simp only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,physicalBlockMean_mul_physicalLift]
  rfl

theorem Good.traceBound {x : ℝ} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}
    (g : Good D E r h γ C x X) (H : TwoPoint D E r h K) (a : Pair E r h γ N z w)
    {A : InternalMatrix d} (ha : Test D z.re A) :
    ‖trace ((P.evaluate z X)⁻¹*fullPhysicalLift A*(P.evaluate w X)⁻¹*(fullPhysicalLift A)ᴴ)‖ ≤
      (N:ℝ)*(dimC d * (K+x*psi N (height z w))) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast g.pos
  rw [fullPhysicalLift_conjTranspose,← inv_mul_le_iff₀ hn,← Complex.norm_natCast,
    ← norm_inv,← norm_mul,fullPairTrace]
  have hb : ‖Aᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact ha.1
  exact (normTraceOp _).trans (mul_le_mul_of_nonneg_left
    ((prodNorm (g.regularBound H a ha) hb).trans_eq (mul_one _)) dimC_pos.le)

theorem fourTraces {m : Type*} [Fintype m] (G H A : Matrix m m ℂ) {Z : ℝ}
    (h1 : ‖trace (G*A*H*Aᴴ)‖ ≤ Z) (h2 : ‖trace (G*A*Hᴴ*Aᴴ)‖ ≤ Z)
    (h3 : ‖trace (Gᴴ*A*H*Aᴴ)‖ ≤ Z) (h4 : ‖trace (Gᴴ*A*Hᴴ*Aᴴ)‖ ≤ Z) :
    ‖trace (hermitianImag G*A*hermitianImag H*Aᴴ)‖ ≤ Z := by
  simp only [hermitianImag,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    norm_mul,norm_inv,Complex.norm_I,Complex.norm_ofNat,mul_one]
  simp only [Matrix.mul_sub,Matrix.sub_mul,trace_sub]
  have h := (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h1 h3)) ((norm_sub_le _ _).trans (add_le_add h2 h4)))
  linarith

theorem Good.four {x : ℝ} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}
    (g : Good D E r h γ C x X) (H : TwoPoint D E r h K) (a : Pair E r h γ N z w)
    (hX : ∀ i, (X i)ᴴ = X i) {A : InternalMatrix d} (ha : Test D z.re A) :
    ‖trace (hermitianImag (P.evaluate z X)⁻¹*fullPhysicalLift A*
      hermitianImag (P.evaluate w X)⁻¹*(fullPhysicalLift A)ᴴ)‖ ≤
      (N:ℝ)*(dimC d * (K+x*psi N (height z w))) := by
  have im (t : ℂ) : (star t).im = - t.im := rfl
  have ref (t : ℂ) : (P.evaluate (star t) X)⁻¹ = ((P.evaluate t X)⁻¹)ᴴ := by
    rw [P.evaluate_adjoint X hX, Matrix.conjTranspose_nonsing_inv]
  have ht (u v : ℂ) (h : Pair E r h γ N u v) (h' : Test D u.re A) :=
    g.traceBound H h h'
  apply fourTraces
  · exact ht z w a ha
  · simpa only [ref,height,im,abs_neg] using
      ht z (star w) (by simpa [Pair,height] using a) ha
  · simpa only [ref,height,im,abs_neg] using
      ht (star z) w (by simpa [Pair,height] using a) (by simpa using ha)
  · simpa only [ref,height,im,abs_neg] using
      ht (star z) (star w) (by simpa [Pair,height] using a) (by simpa using ha)

#print axioms Good.four
end PolynomialWigner.Paper45
