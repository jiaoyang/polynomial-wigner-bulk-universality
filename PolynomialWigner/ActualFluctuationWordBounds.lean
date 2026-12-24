import PolynomialWigner.ActualFluctuationWords
import PolynomialWigner.SharpMinorGoodEvents

/-! Actual resolvent words inherit one square-root factor per off-diagonal
atom. Inverse diagonals have a deterministic bound, and their difference from
the physical inverse gains one further square-root factor. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P}

namespace FluctuationWord

theorem norm_eval_le_degree {ι : Type*} [DecidableEq ι]
    (v : Atom ι → InternalMatrix d) (w : List (Atom ι)) (C ψ : ℝ)
    (hC : 0 ≤ C) (hψ : 0 ≤ ψ)
    (hv : ∀b∈w,‖v b‖ ≤ C*ψ^b.degree) :
    ‖eval v w‖ ≤ ((d+1:ℝ)*C)^w.length*ψ^(degree w) := by
  induction w with
  | nil =>
    simp only [eval_nil,List.length_nil,degree_nil,pow_zero,mul_one]
    apply (Matrix.norm_le_iff (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  | cons b w ih =>
    rw [eval_cons,List.length_cons,degree_cons]
    have hb := hv b (by simp)
    have hw := ih (fun b hb=>hv b (by simp [hb]))
    apply (internalMatrix_norm_mul_le _ _).trans
    calc
      _ ≤ (d+1:ℝ)*(C*ψ^b.degree)*(((d+1:ℝ)*C)^w.length*ψ^(degree w)) := by gcongr
      _ = _ := by rw [pow_succ,pow_add]; ring

 theorem actualAtom_norm_on_sharpMinorGood
    {E δ Q γ ε : ℝ} {q : ℕ} {ω : Ω}
    (hω : ω∈sharpMinorGood W P D E δ Q q γ ε N) (hQ : 0 ≤ Q)
    (z : ℂ) (hre : |z.re-E| ≤ δ) (him : (N:ℝ)^(γ-1) ≤ |z.im|) (hu : |z.im| ≤ 1)
    (b : Atom (Fin N)) (hb : b.Valid) (hcard : b.deletedLabels.card ≤ q) :
    ‖actualAtom P z (fun r=>W.X N r ω) b‖ ≤
      (1+2*Q)*((N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|))^b.degree := by
  have hψ : 0 ≤ (N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) := by positivity
  cases b with
  | inverse S i =>
    have hh := (hω z S i i hre him hu hcard hb hb).2
    simpa only [actualAtom,Atom.degree,pow_zero,mul_one] using hh.trans (by linarith : 2*Q ≤ 1+2*Q)
  | off S i j =>
    have hh := (hω z S i j hre him hu hcard hb.1 hb.2.1).1
    simp only [hb.2.2,ite_false,sub_zero] at hh
    simp only [actualAtom,Atom.degree,pow_one]
    exact hh.trans (le_mul_of_one_le_left hψ (by linarith))

 theorem actualWord_norm_on_sharpMinorGood
    {E δ Q γ ε : ℝ} {q : ℕ} {ω : Ω}
    (hω : ω∈sharpMinorGood W P D E δ Q q γ ε N) (hQ : 0 ≤ Q)
    (z : ℂ) (hre : |z.re-E| ≤ δ) (him : (N:ℝ)^(γ-1) ≤ |z.im|) (hu : |z.im| ≤ 1)
    (w : List (Atom (Fin N))) (hvalid : ∀b∈w,b.Valid) (hcard : ∀b∈w,b.deletedLabels.card ≤ q) :
    ‖eval (actualAtom P z (fun r=>W.X N r ω)) w‖ ≤
      ((d+1:ℝ)*(1+2*Q))^w.length*
        ((N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|))^(degree w) := by
  apply norm_eval_le_degree _ _ _ _ (by positivity) (by positivity)
  intro b hb
  exact actualAtom_norm_on_sharpMinorGood hω hQ z hre him hu b (hvalid b hb) (hcard b hb)

end FluctuationWord

 theorem internalMatrix_inverse_difference_norm (A G M Q : InternalMatrix d)
    (hAG : A*G=1) (hMQ : M*Q=1) :
    ‖A-Q‖ ≤ (d+1:ℝ)^2*‖A‖*‖G-M‖*‖Q‖ := by
  have hid : A-Q=A*(M-G)*Q := by
    calc
      _ = A*(M*Q)-(A*G)*Q := by rw [hMQ,hAG,mul_one,one_mul]
      _ = _ := by noncomm_ring
  rw [hid]
  apply (internalMatrix_norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _)).trans_eq
  rw [norm_sub_rev]
  ring

 theorem deletedInverseDiagonal_difference_on_sharpMinorGood
    {p : NCPolynomial k} (hP : P.Realizes p) {E δ Q γ ε : ℝ} {q : ℕ} {ω : Ω}
    (hω : ω∈sharpMinorGood W P D E δ Q q γ ε N)
    (z : ℂ) (hz : z.im≠0) (hre : |z.re-E| ≤ δ)
    (him : (N:ℝ)^(γ-1) ≤ |z.im|) (hu : |z.im| ≤ 1)
    (hQ : ‖(D.M z)⁻¹‖ ≤ Q) (S : Finset (Fin N)) (hcard : S.card ≤ q)
    (i : Fin N) (hi : i∉S) :
    ‖P.deletedInverseDiagonal z (fun r=>W.X N r ω) S i-(D.M z)⁻¹‖ ≤
      (2*(d+1:ℝ)^2*Q^2)*((N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|)) := by
  have hh := hω z S i i hre him hu hcard hi hi
  simp only [ite_true] at hh
  have hQ0 := (norm_nonneg ((D.M z)⁻¹)).trans hQ
  have hbound := internalMatrix_inverse_difference_norm
    (P.deletedInverseDiagonal z (fun r=>W.X N r ω) S i)
    (P.deletedResolvent z (fun r=>W.X N r ω) S i i) (D.M z) (D.M z)⁻¹
    (P.deletedInverseDiagonal_mul_diagonal hP z hz _ (fun r=>W.hermitian N r ω) S i hi)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz)))
  apply hbound.trans
  calc
    _ ≤ (d+1:ℝ)^2*(2*Q)*((N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|))*Q := by gcongr; exact hh.2; exact hh.1
    _ = _ := by ring

end PolynomialWigner
