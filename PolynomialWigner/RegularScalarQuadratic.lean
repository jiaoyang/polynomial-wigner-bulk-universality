import PolynomialWigner.MicroscopicQuadraticError
import PolynomialWigner.BoundaryAnalytic

/-! Lemma 4.5 for the physical regular-energy boundary data. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Pencil
variable {k d : ℕ} (P : Pencil k d)

/-- Actual regularity supplies the two Dyson roots. A microscopic matrix
decomposition then gives the scalar quadratic approximation at the same rate. -/
theorem scalar_quadratic_from_regular_decomposition
    (D : DysonData P) (E : ℝ) (b : BoundaryData d) (hreg : RegularAt D E b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : ℕ → Ω → InternalMatrix d) (s δ : ℕ → Ω → ℂ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, a N≤1)
    (hT : StochasticallyDominated μ (fun N ω => ‖T N ω-b.U-s N ω • b.P‖) a)
    (hs : StochasticallyDominated μ (fun N ω => ‖s N ω‖) (fun _ => 1))
    (hδ : StochasticallyDominated μ (fun N ω => ‖δ N ω‖) a) :
    StochasticallyDominated μ (fun N ω =>
      ‖quadraticDefect (d+1) (P.constant ((E:ℂ)+δ N ω)) (varianceMap P.K) (T N ω) -
        Matrix.trace (varianceMap P.K b.P*b.P)*((s N ω)^2+1)‖) a := by
  have hp := dyson_boundary_identity_of_tendsto D E hreg.2.2
  have hm := boundary_minus_dyson P E b hp
  have hm' : (P.constant E-varianceMap P.K (b.U+(-Complex.I) • b.P))*
      (b.U+(-Complex.I) • b.P)=1 := by
    simpa only [BoundaryData.minus,neg_smul,sub_eq_add_neg] using hm
  have hh := microscopic_quadratic_error_stochasticallyDominated
    (P.constant E) (distinguished d) b.U b.P P.K hp hm'
    (fun N ω => T N ω-b.U-s N ω • b.P) s δ a ha hT hs hδ
  have hK (z : ℂ) : P.constant E-z • distinguished d=P.constant ((E:ℂ)+z) := by
    simp only [Pencil.constant,add_smul]
    abel
  have ht (N : ℕ) (ω : Ω) : b.U+s N ω • b.P+(T N ω-b.U-s N ω • b.P)=T N ω := by
    abel
  simpa only [hK,ht,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hh

end Pencil
end PolynomialWigner
