import PolynomialWigner_Paper.PairEstimate

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

theorem TwoPoint.shrink (H : TwoPoint D E r h K) {s : ℝ} (hs : 0 < s) (hl : s ≤ r) :
    TwoPoint D E s h K := by
  have ha {z w} (a : InBand E s h z w) : InBand E r h z w :=
    {a with interval := a.interval.trans hl}
  exact ⟨⟨hs,H.valid.2.1,H.valid.2.2.1,fun x hx => H.valid.2.2.2.1 x (hx.trans hl),
    fun z w e hx => H.valid.2.2.2.2 z w e (hx.trans hl)⟩,H.positive,
    fun z w a => H.inverse z w (ha a),fun z w a => H.regular z w (ha a),
    fun z w a => H.dual z w (ha a),fun z w a => H.traceBound z w (ha a),
    fun z w a => H.identity z w (ha a)⟩

structure Good (D : DysonData P) (E r h γ C x : ℝ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Prop where
  pos : 0 < N
  points : ∀ z w, Pair E r h γ N z w →
    ∀ i, Point (invs (pencils P z w X) i) (height z w) C
  first : ∀ z w, Pair E r h γ N z w →
    ‖mean (P.physicalResolvent z X) - D.M z‖ ≤ x*rho N (height z w)
  second : ∀ z w, Pair E r h γ N z w → ∀ A T, ‖A‖ ≤ 1 → IsSolution D z w A T →
    ‖mean (P.physicalTwoResolvent z w X A) - T‖ ≤ x*psi N (height z w)

theorem Pair.swap (a : Pair E r h γ N z w) : Pair E r h γ N w z :=
  ⟨a.1.symm,by rw [← a.1]; exact a.2.1,a.band.right,a.band.left,
    by simpa only [height,min_comm] using a.2.2.2.2.1,a.band.small₂,a.band.small₁⟩

theorem height_swap (z w : ℂ) : height w z = height z w := min_comm _ _

theorem makeGood {p : NCPolynomial k} (hp : P.Realizes p) (H : TwoPoint D E r h K)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hh : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) {L J x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (hc : pairCost P L (blockConstant d*C) J K * x ≤ y)
    (hm : ∀ z : ℂ, |z.re-E| ≤ r → z.im ≠ 0 → ‖D.M z‖ ≤ L)
    (pt : ∀ z : ℂ, |z.re-E| ≤ r → (N:ℝ)^(γ-1) ≤ |z.im| → |z.im| ≤ 1 →
      Point (P.evaluate z X)⁻¹ |z.im| C)
    (one : ∀ z : ℂ, |z.re-E| ≤ r → (N:ℝ)^(γ-1) ≤ |z.im| → |z.im| ≤ 1 →
      ‖P.resolventMean z X - D.M z‖ ≤ x / ((N:ℝ)*|z.im|))
    (src : ∀ z w : ℂ, Pair E r h γ N z w → ∀ A, ‖A‖ ≤ 1 →
      ‖source P X z w A‖ ≤ J*x*psi N (height z w)) :
    Good D E r h γ C y X := by
  have hu (t : ℂ) (ht : t.im ≠ 0) : IsUnit (P.evaluate t X) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hp N _ _ hh ht).1)
  have small := H.valid.2.2.1
  have leg (z w) (a : Pair E r h γ N z w) : Point (P.evaluate z X)⁻¹ (height z w) C :=
    (pt z a.2.1 (a.2.2.2.2.1.trans (min_le_left _ _)) (a.band.small₁.trans small)).lower
      a.heightPos (min_le_left _ _)
  have pts (z w) (a : Pair E r h γ N z w) :
      ∀ i, Point (invs (pencils P z w X) i) (height z w) C := by
    intro i
    cases i
    · exact leg z w a
    · have hh' := leg w z a.swap
      rw [height_swap z w] at hh'
      exact hh'
  have fst (z w) (a : Pair E r h γ N z w) :
      ‖mean (P.physicalResolvent z X) - D.M z‖ ≤ x*rho N (height z w) :=
    oneError a.heightPos hn hx (min_le_left _ _)
      (one z a.2.1 (a.2.2.2.2.1.trans (min_le_left _ _)) (a.band.small₁.trans small))
  refine ⟨hn,pts,fun z w a => (fst z w a).trans (mul_le_mul_of_nonneg_right hy
    (by have := a.heightPos; unfold rho; positivity)),?_⟩
  intro z w a A T ha ht
  have hf := fst w z a.swap
  rw [height_swap z w] at hf
  have hb := pairMean _ A (pts z w a)
  have he := a.heightPos
  have hl := blockConstant_nonneg (d:=d)
  have hC := zero_le_one.trans (pts z w a false).const
  have hb' := hb.trans (mul_le_of_le_one_right (by positivity) ha)
  exact (pairEstimate H a X hn (hu z a.band.left) (hu w a.band.right) ha ht
    (hm z a.2.1 a.band.left) (fst z w a) hf hb' (src z w a A ha)).trans
      (mul_le_mul_of_nonneg_right hc (by unfold psi; positivity))

#print axioms makeGood
end PolynomialWigner.Paper45
