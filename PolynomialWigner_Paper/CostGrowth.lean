import PolynomialWigner_Paper.JetPrice
import PolynomialWigner_Paper.RoughPoint

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d k : ℕ} (P : Pencil k d) (K : InternalMatrix d) {C : ℝ → ℝ} (hC : CutoffPolynomialBound C)
set_option maxHeartbeats 1500000

theorem growthMax {f g : ℝ → ℝ} (hf : CutoffPolynomialBound f) (hg : CutoffPolynomialBound g) :
    CutoffPolynomialBound (fun x => max (f x) (g x)) := by
  obtain ⟨b,hb,n,h⟩ := hf.abs.add hg.abs
  refine ⟨b,hb,n,?_⟩
  intro x hx
  specialize h x hx
  rw [abs_of_nonneg (by positivity)] at h
  apply le_trans _ h
  dsimp only
  rcases le_total (f x) (g x) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)

open CutoffPolynomialBound
include hC

theorem chainGrowth (d : ℕ) : CutoffPolynomialBound (fun R => chainConstant d (C R)) := by
  have hu := ((const (dimC d)).mul hC).sqrt
  exact growthMax (growthMax hC (growthMax ((const _).mul hC) ((const _).mul (hC.pow 2))))
    (growthMax hu (growthMax (hC.mul hu) ((hC.pow 2).mul hu)))

theorem capGrowth (e : SupportedResolventWord) (n : ℕ) :
    CutoffPolynomialBound (fun R => cap (C R) K e n) := by
  apply CutoffPolynomialBound.sum (Finset.range (n+1)) (fun m R => jetCost (C R) K e m)
  intro m _
  exact (const _).mul (((const _).mul (chainGrowth hC d)).pow m)

theorem splitGrowth (M : ℝ) (n : ℕ) :
    CutoffPolynomialBound (fun R => splitConstant P K (C R) M n) := by
  have hh (e f : SupportedResolventWord) :
      CutoffPolynomialBound (fun R => splitScale P K (C R) M e f n) :=
    (((const _).mul (capGrowth K hC e n)).mul (capGrowth K hC f n)).mul (const M)
  exact (const _).mul ((hh _ _).add (hh _ _))

theorem mainGrowth (M : ℝ) : CutoffPolynomialBound (fun R => mainCost P (C R) M) := by
  unfold mainCost
  dsimp only
  repeat' first | exact hC | exact const _ | apply CutoffPolynomialBound.add |
    apply CutoffPolynomialBound.mul

theorem rawGrowth (M : ℝ) : CutoffPolynomialBound (fun R => rawCost P (C R) M) := by
  unfold rawCost
  dsimp only
  repeat' first | exact hC | exact const _ | apply CutoffPolynomialBound.add |
    apply CutoffPolynomialBound.mul

theorem baseGrowth (M : ℝ) (r : ℕ) :
    CutoffPolynomialBound (fun R => baseCost P (C R) M r) := by
  apply (rawGrowth P hC M).abs.add
  apply CutoffPolynomialBound.sum _ (fun a R => ∑ n ∈ Finset.range (r+1),
    (|pCost (P.K a) (C R) M n| + |yCost P (P.K a) (C R) M n|))
  intro a _
  apply CutoffPolynomialBound.sum _ (fun n R =>
    (|pCost (P.K a) (C R) M n| + |yCost P (P.K a) (C R) M n|))
  intro n _
  have ht := (const ‖P.K a‖).mul (chainGrowth hC d)
  exact (((const _).mul (ht.pow (n+1))).mul (const M)).abs.add
    ((((const _).mul (ht.pow n)).mul (mainGrowth P hC M)).add (splitGrowth P _ hC M n)).abs

#print axioms baseGrowth
end PolynomialWigner.Paper45
