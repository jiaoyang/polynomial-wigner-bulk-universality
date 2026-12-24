import PolynomialWigner.SupportedResolventJets
import PolynomialWigner.HermitianEntryJets

/-! Actual all-order derivatives of one resolvent, with fixed-support bounds.
This supplies the single-resolvent derivatives in Lemma 4.3. -/
noncomputable section
namespace PolynomialWigner
namespace SupportedResolventWord

/-- The actual mixed derivative word of a single resolvent. -/
def mixedSingle (q : ℕ × ℕ) : SupportedResolventWord :=
  (differentiate false)^[q.1] ((differentiate true)^[q.2] (.single false))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem jet_eq_single_supported (F : BivariateSmoothJet) (G : ℝ → ℝ → A)
    (U : Bool → A) (φ : A →L[ℝ] ℂ)
    (hGx : ∀ x y, HasDerivAt (fun t => G t y) (G x y*U false*G x y) x)
    (hGy : ∀ x y, HasDerivAt (fun t => G x t) (G x y*U true*G x y) y)
    (hzero : ∀ x y, F.value (0,0) x y=φ (G x y)) (q : ℕ × ℕ) (x y : ℝ) :
    F.value q x y=φ (eval (fun _ => G x y) 0 U (mixedSingle q)) := by
  have hbase (b : ℕ) : ∀ x y, F.value (0,b) x y=
      φ (eval (fun _ => G x y) 0 U ((differentiate true)^[b] (.single false))) := by
    induction b with
    | zero => exact hzero
    | succ b ih =>
      intro x y
      have hd := F.deriv_y (0,b) x y
      have he : (fun t => F.value (0,b) x t)=
          fun t => φ (eval (fun _ => G x t) 0 U ((differentiate true)^[b] (.single false))) :=
        funext (ih x)
      rw [he] at hd
      have hw := φ.hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_eval ((differentiate true)^[b] (.single false)) (fun _ t => G x t)
          (fun _ => 0) U true y (fun _ => hGy x y) (by simpa using hasDerivAt_const y (0:A)))
      simpa only [Function.iterate_succ_apply'] using hd.unique hw
  rcases q with ⟨a,b⟩
  induction a generalizing x y with
  | zero => exact hbase b x y
  | succ a ih =>
    have hd := F.deriv_x (a,b) x y
    have he : (fun t => F.value (a,b) t y)=
        fun t => φ (eval (fun _ => G t y) 0 U (mixedSingle (a,b))) :=
      funext (fun t => ih t y)
    rw [he] at hd
    have hw := φ.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_eval (mixedSingle (a,b)) (fun _ t => G t y)
        (fun _ => 0) U false x (fun _ => hGx x y) (by simpa using hasDerivAt_const x (0:A)))
    simpa only [mixedSingle,Function.iterate_succ_apply'] using hd.unique hw

variable [CompleteSpace A]

theorem inverse_single_jet_eq_supported (L : A) (U : Bool → A)
    (h : ∀ x y : ℝ, IsUnit (L-x•U false-y•U true))
    (φ : A →L[ℝ] ℂ) (F : BivariateSmoothJet)
    (hzero : ∀ x y, F.value (0,0) x y=φ (Ring.inverse (L-x•U false-y•U true)))
    (q : ℕ × ℕ) (x y : ℝ) :
    F.value q x y=φ (eval (fun _ => Ring.inverse (L-x•U false-y•U true)) 0 U (mixedSingle q)) := by
  exact jet_eq_single_supported F (fun x y => Ring.inverse (L-x•U false-y•U true)) U φ
    (fun x y => inversePair_hasDerivAt_x L L U false x y (h x y))
    (fun x y => inversePair_hasDerivAt_y L L U false x y (h x y)) hzero q x y

end SupportedResolventWord
end PolynomialWigner
