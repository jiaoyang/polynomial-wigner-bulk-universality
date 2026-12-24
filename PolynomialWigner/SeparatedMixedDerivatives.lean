import PolynomialWigner.AnchoredMixedDerivatives
import PolynomialWigner.LoopEquations

/-! Mixed first derivatives of a separated product are literal products of
one-dimensional derivatives. The statement concerns actual coordinate and
Fréchet derivatives and supplies the ratio-to-resolvent moment bridge. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
open CMS

/-- A derivative word with no repeated coordinate differentiates each selected
factor once and leaves every other factor unchanged. -/
theorem wordDerivative_separated_product {d : ℕ} (w : List (Fin d)) (hw : w.Nodup)
    (f : Fin d → ℂ → ℂ) (hf : ∀i,Differentiable ℂ (f i)) (z : Point d) :
    wordDerivative w (fun u => ∏i,f i (u i)) z =
      ∏i,if i∈w then deriv (f i) (z i) else f i (z i) := by
  classical
  induction w generalizing z with
  | nil => simp [wordDerivative]
  | cons i w ih =>
    have hin : i∉w := (List.nodup_cons.mp hw).1
    have hwn := (List.nodup_cons.mp hw).2
    have heq : wordDerivative w (fun u => ∏j,f j (u j)) =
        fun u => ∏j,if j∈w then deriv (f j) (u j) else f j (u j) :=
      funext (fun u => ih hwn u)
    rw [wordDerivative,heq]
    unfold coordDeriv
    have hprod : (fun t : ℂ => ∏j,
        if j∈w then deriv (f j) (Function.update z i t j) else f j (Function.update z i t j)) =
        fun t => f i t * ∏j∈Finset.univ.erase i,
          if j∈w then deriv (f j) (z j) else f j (z j) := by
      funext t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [hin,if_false,Function.update_same]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hprod,((hf i (z i)).hasDerivAt.mul_const _).deriv]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [List.mem_cons,eq_self_iff_true,true_or,if_true]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp only [(Finset.mem_erase.mp hj).1,false_or]

theorem wordDerivative_eq_coordinateJet {d : ℕ} (w : List (Fin d))
    (f : Point d → ℂ) (hf : ∀z,AnalyticAt ℂ f z) (z : Point d) :
    wordDerivative w f z = coordinateJet w.length f z w.get := by
  induction w generalizing z with
  | nil => simp [wordDerivative,coordinateJet]
  | cons i w ih =>
    have heq : wordDerivative w f = fun z => coordinateJet w.length f z w.get := funext ih
    rw [wordDerivative,heq,coordDeriv_coordinateJet (hf z)]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

/-- The full square-free derivative in all coordinates is the product of the
first derivatives of the separated factors. -/
theorem iteratedFDeriv_separated_product {d : ℕ}
    (f : Fin d → ℂ → ℂ) (hf : ∀i,Differentiable ℂ (f i)) (z : Point d) :
    iteratedFDeriv ℂ d (fun u => ∏i,f i (u i)) z (fun i => Pi.single i 1) =
      ∏i,deriv (f i) (z i) := by
  classical
  have ha : ∀z,AnalyticAt ℂ (fun u : Point d => ∏i,f i (u i)) z := by
    intro z
    exact Finset.analyticAt_prod _ (fun i _ => ((hf i).analyticAt (z i)).comp (f := fun u : Point d => u i) (analyticAt_coord z i))
  have h := wordDerivative_separated_product (List.finRange d) (List.nodup_finRange d) f hf z
  rw [wordDerivative_eq_coordinateJet _ _ ha] at h
  simp only [List.mem_finRange,if_true] at h
  simp only [coordinateJet] at h
  convert h using 1 <;> simp [List.length_finRange,List.get_finRange]
  have hcast (n : ℕ) (hn : n=d) :
      (iteratedFDeriv ℂ n (fun u => ∏i,f i (u i)) z
        (fun k => Pi.single (Fin.cast hn k) 1)) =
      iteratedFDeriv ℂ d (fun u => ∏i,f i (u i)) z (fun i => Pi.single i 1) := by
    subst n
    rfl
  exact (hcast _ List.length_finRange).symm

/-- Genuine numerator derivatives at the diagonal give the product of actual
anchored resolvents, including mixed upper and lower half-plane choices. -/
theorem iteratedFDeriv_entireRatios_diagonal {q : ℕ} (s : AnchoredCountingState)
    (v : Fin q → ℂ) (hv : ∀j,(v j).im≠0) :
    iteratedFDeriv ℂ q (fun u => entireCharacteristicRatios s u v) v
      (fun i => Pi.single i 1) = (-1:ℂ)^q * ∏j,anchoredNevanlinna s (v j) := by
  change iteratedFDeriv ℂ q (fun u => ∏j,entireCharacteristicRatio s (u j) (v j)) v
    (fun i => Pi.single i 1) = _
  rw [iteratedFDeriv_separated_product
    (fun j u => entireCharacteristicRatio s u (v j))
    (fun j => differentiable_entireCharacteristicRatio_numerator s (v j))]
  have hd (j : Fin q) : deriv (fun u => entireCharacteristicRatio s u (v j)) (v j) =
      -anchoredNevanlinna s (v j) := by
    simpa only [entireCharacteristicRatio_self s (hv j),mul_one] using
      (hasDerivAt_entireCharacteristicRatio_numerator s (v := v j) (hv j)).deriv
  simp_rw [hd]
  simp only [Finset.prod_neg,Finset.card_univ,Fintype.card_fin]

/-- The actual numerator-only family inherits the common measurable power
series from the joint numerator-denominator family. -/
theorem hasAnchoredPowerSeries_entireRatios_numerators {q : ℕ}
    (u v : Fin q → ℂ) (hv : ∀j,(v j).im≠0) :
    HasAnchoredPowerSeries (fun s z => entireCharacteristicRatios s z v) u := by
  let L : (Fin q → ℂ) →L[ℂ] ((Fin q → ℂ) × (Fin q → ℂ)) :=
    (ContinuousLinearMap.id ℂ (Fin q → ℂ)).prod 0
  have hL : ‖L‖≤1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    simp [L,Prod.norm_def]
  have hf : HasAnchoredPowerSeries
      (fun s (p : (Fin q → ℂ) × (Fin q → ℂ)) => entireCharacteristicRatios s p.1 p.2)
      (L u+(0,v)) := by
    simpa [L] using hasAnchoredPowerSeries_entireRatios_joint u v hv
  simpa [L] using HasAnchoredPowerSeries.comp_affine L hL (0,v) u hf

/-- Every mixed moment of actual anchored resolvents is integrable and equals
the full square-free numerator derivative of the actual ratio expectation. -/
theorem expectedEntireRatios_diagonal_mixed_moment {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (v : Fin q → ℂ) (hv : ∀j,(v j).im≠0) :
    Integrable (fun s => ∏j,anchoredNevanlinna s (v j)) ν ∧
    iteratedFDeriv ℂ q (fun u => expectedEntireCharacteristicRatios ν u v) v
      (fun i => Pi.single i 1) =
      (-1:ℂ)^q * ∫s,∏j,anchoredNevanlinna s (v j) ∂ν := by
  obtain ⟨hi,heq⟩ := (hasAnchoredPowerSeries_entireRatios_numerators v v hv).integral_iteratedFDeriv_apply ν ha he q (fun i => Pi.single i 1)
  simp_rw [iteratedFDeriv_entireRatios_diagonal _ v hv] at hi heq
  constructor
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero q (by norm_num : (-1:ℂ)≠0))) _).mp hi
  · simpa only [expectedEntireCharacteristicRatios,integral_const_mul] using heq

end PolynomialWigner
