import PolynomialWigner.TwoRatioContinuation
import PolynomialWigner.SineMixedBoundary
import PolynomialWigner.LoopEquations

/-! Actual resolvent moments obtained from the proved ratio transforms, and
analytic continuation of their mixed derivatives to pairwise distinct real
spectral parameters. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory Set
namespace PolynomialWigner
open CMS

theorem wordDerivative_blockFunction_left {n m : ℕ} (w : List (Fin n))
    (F : Point n → Point m → ℂ) :
    wordDerivative (w.map (Fin.castAdd m)) (blockFunction F) =
      blockFunction (fun u v => wordDerivative w (fun t => F t v) u) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,wordDerivative,ih,coordDeriv_blockFunction_left]
    rfl

lemma fullWordDerivative_eq_iteratedFDeriv {q : ℕ} (f : Point q → ℂ)
    (v : Point q) (hf : AnalyticAt ℂ f v) :
    wordDerivative (List.finRange q) f v =
      iteratedFDeriv ℂ q f v (fun i => Pi.single i 1) := by
  classical
  rw [wordDerivative_eq_coordinateJet_on _ (isOpen_analyticAt ℂ f) f
    (fun _ h => h) v hf]
  unfold coordinateJet
  have hcast (n : ℕ) (hn : n=q) :
      (iteratedFDeriv ℂ n f v (fun k => Pi.single (Fin.cast hn k) 1)) =
      iteratedFDeriv ℂ q f v (fun i => Pi.single i 1) := by
    subst n
    rfl
  have hg : (fun k : Fin (List.finRange q).length => (Pi.single ((List.finRange q).get k) (1:ℂ) : Point q)) =
      (fun k => (Pi.single (Fin.cast List.length_finRange k) (1:ℂ) : Point q)) := by
    funext k
    exact congrArg (fun i : Fin q => (Pi.single i (1:ℂ) : Point q)) (List.get_finRange k.isLt)
  rw [hg]
  exact hcast _ List.length_finRange

lemma analyticAt_append_const {n m : ℕ} (u : Point n) (v : Point m) :
    AnalyticAt ℂ (fun t : Point n => Fin.append t v) u := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using analyticAt_coord u j
  · simpa only [Fin.append_right] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Point n => v j) u)

lemma analyticAt_polynomialCauchyRatio_numerator {q : ℕ}
    (η : Fin q → Bool) (u v : Point q)
    (hu : Matrix.det (polynomialCauchyMatrix u v)≠0) :
    AnalyticAt ℂ (fun t => polynomialCauchyRatio η t v) u := by
  have h := analyticAt_polynomialCauchyRatio η (Fin.append u v)
    (by simpa only [Fin.append_left,Fin.append_right] using hu)
  simpa only [Function.comp_def,Fin.append_left,Fin.append_right] using
    h.comp (f := fun t : Point q => Fin.append t v) (analyticAt_append_const u v)

/-- The analytic continuation of the actual mixed resolvent moment. -/
def cauchyRatioMoment {q : ℕ} (η : Fin q → Bool) (v : Point q) : ℂ :=
  (-1:ℂ)^q * iteratedFDeriv ℂ q (fun u => polynomialCauchyRatio η u v) v
    (fun i => Pi.single i 1)

lemma cauchyRatioMoment_eq_word {q : ℕ} (η : Fin q → Bool) (v : Point q)
    (hv : Function.Injective v) :
    cauchyRatioMoment η v = (-1:ℂ)^q *
      wordDerivative ((List.finRange q).map (Fin.castAdd q))
        (blockFunction (polynomialCauchyRatio η)) (Fin.append v v) := by
  rw [wordDerivative_blockFunction_left,blockFunction_append,
    fullWordDerivative_eq_iteratedFDeriv _ _
      (analyticAt_polynomialCauchyRatio_numerator η v v
        (polynomialCauchyMatrix_self_det_ne_zero v hv))]
  rfl

/-- Analyticity of the moment continuation is a consequence of the genuine
joint ratio jets, not an independent moment regularity hypothesis. -/
theorem continuousAt_cauchyRatioMoment {q : ℕ} (η : Fin q → Bool)
    (v : Point q) (hv : Function.Injective v) : ContinuousAt (cauchyRatioMoment η) v := by
  have ha := analyticAt_wordDerivative ((List.finRange q).map (Fin.castAdd q))
    (analyticAt_polynomialCauchyRatio_diagonal η v hv)
  have hc : ContinuousAt (fun w : Point q => (-1:ℂ)^q *
      wordDerivative ((List.finRange q).map (Fin.castAdd q))
        (blockFunction (polynomialCauchyRatio η)) (Fin.append w w)) v := by
    exact continuousAt_const.mul (ha.continuousAt.comp (f := fun w : Point q => Fin.append w w)
      (show ContinuousAt (fun w : Point q => Fin.append w w) v from by
        apply continuousAt_pi.mpr
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
          simpa only [Fin.append_left,Fin.append_right] using (continuous_apply j).continuousAt))
  have hinj : ∀ᶠ w in nhds v,Function.Injective w := by
    have hn : ∀i j, i≠j → ∀ᶠ w : Point q in nhds v,w i≠w j := by
      intro i j hij
      exact ((continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt).eventually_ne (sub_ne_zero.mpr (hv.ne hij)) |>.mono (fun w hw => sub_ne_zero.mp hw)
    have hi (i j : Fin q) : ∀ᶠ w : Point q in nhds v,i≠j → w i≠w j := by
      by_cases hij : i=j
      · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hij))
      · exact (hn i j hij).mono (fun _ hw _ => hw)
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hi i))] with w hw
    intro i j hij
    by_contra hne
    exact hw i j hne hij
  exact hc.congr (hinj.mono (fun w hw => (cauchyRatioMoment_eq_word η w hw).symm))

/-- A proved cleared ratio identity determines the actual mixed resolvent
moment on every chosen denominator half-plane. -/
theorem integral_resolvent_product_of_cleared_ratio {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q → Bool) (v : Point q) (hv : Function.Injective v)
    (hoff : ∀j,(v j).im≠0)
    (hclear : ∀u,expectedEntireCharacteristicRatios ν u v *
      Matrix.det (polynomialCauchyMatrix u v) = Matrix.det (exponentialCauchyMatrix η u v)) :
    Integrable (fun s => ∏j,anchoredNevanlinna s (v j)) ν ∧
      (∫s,∏j,anchoredNevanlinna s (v j) ∂ν) = cauchyRatioMoment η v := by
  obtain ⟨hi,hm⟩ := expectedEntireRatios_diagonal_mixed_moment ν ha he v hoff
  refine ⟨hi,?_⟩
  have hne : ∀ᶠ u in nhds v,Matrix.det (polynomialCauchyMatrix u v)≠0 :=
    (analyticAt_polynomialCauchyDeterminant_numerator v v).continuousAt.eventually_ne
      (polynomialCauchyMatrix_self_det_ne_zero v hv)
  have heq : (fun u => expectedEntireCharacteristicRatios ν u v) =ᶠ[nhds v]
      fun u => polynomialCauchyRatio η u v := hne.mono (fun u hu =>
        (eq_div_iff hu).mpr (hclear u))
  have heq' : (fun u => expectedEntireCharacteristicRatios ν u v) =ᶠ[𝓝[Set.univ] v]
      fun u => polynomialCauchyRatio η u v := by simpa using heq
  have hd := heq'.iteratedFDerivWithin_eq (𝕜 := ℂ) heq.eq_of_nhds q
  simp only [iteratedFDerivWithin_univ] at hd
  unfold cauchyRatioMoment
  rw [← hd,hm,← mul_assoc,← mul_pow]
  norm_num

/-- Genuine second resolvent moments of every β=2 hierarchy law have the
explicit analytic Cauchy-ratio continuation. -/
theorem integral_resolvent_product_two
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin 2 → Bool) (v : Point 2) (hv : Function.Injective v)
    (hhalf : ∀j,if η j then 0<(v j).im else (v j).im<0) :
    Integrable (fun s => ∏j,anchoredNevanlinna s (v j)) ν ∧
      (∫s,∏j,anchoredNevanlinna s (v j) ∂ν) = cauchyRatioMoment η v := by
  apply integral_resolvent_product_of_cleared_ratio ν ha he η v hv
  · intro j
    have h := hhalf j
    split_ifs at h with hj
    · exact h.ne'
    · exact h.ne
  · exact fun u => expectedEntireRatios_two_cleared ν hh ha he η u v hhalf

end PolynomialWigner
