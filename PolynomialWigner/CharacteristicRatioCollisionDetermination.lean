import PolynomialWigner.LoopEquations

/-! Removing coordinate collisions from the CMS law-determination interface.
Every finite tuple is approached by explicit collision-free perturbations;
joint analyticity then extends equality of the expected ratios to the diagonal. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

/-- A real perturbation keeps every coordinate in its original half-plane. -/
def separateRatioCoordinates {d : ℕ} (z : CMS.Point d) (ε : ℝ) : CMS.Point d :=
  fun j => z j+(ε:ℂ)*(j.val:ℂ)

@[simp] theorem separateRatioCoordinates_im {d : ℕ} (z : CMS.Point d) (ε : ℝ) (j : Fin d) :
    (separateRatioCoordinates z ε j).im = (z j).im := by
  simp [separateRatioCoordinates]

theorem tendsto_separateRatioCoordinates {d : ℕ} (z : CMS.Point d) :
    Tendsto (separateRatioCoordinates z) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds z) := by
  have hc : Continuous (separateRatioCoordinates z) := by
    apply continuous_pi
    intro j
    unfold separateRatioCoordinates
    fun_prop
  have hzero : separateRatioCoordinates z 0 = z := by
    funext j
    simp [separateRatioCoordinates]
  simpa only [hzero] using (hc.tendsto 0).mono_left
    (show nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)

/-- Distinct coordinate slopes separate coincidences; initially distinct
coordinates stay distinct for all sufficiently small positive perturbations. -/
theorem eventually_collisionFree_separateRatioCoordinates {d : ℕ} (z : CMS.Point d) :
    ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), CMS.CollisionFree (separateRatioCoordinates z ε) := by
  have hp (i j : Fin d) : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
      i ≠ j → separateRatioCoordinates z ε i ≠ separateRatioCoordinates z ε j := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (by simp [hij])
    by_cases hzij : z i = z j
    · filter_upwards [eventually_mem_nhdsWithin] with ε hε
      intro _ heq
      simp only [separateRatioCoordinates,hzij,add_right_inj] at heq
      have hεc : (ε:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
      have hv : (i.val:ℂ) = (j.val:ℂ) := mul_left_cancel₀ hεc heq
      exact hij (Fin.ext (by exact_mod_cast hv))
    · have hi := (continuous_apply i).continuousAt.tendsto.comp (tendsto_separateRatioCoordinates z)
      have hj := (continuous_apply j).continuousAt.tendsto.comp (tendsto_separateRatioCoordinates z)
      have hne : {p : ℂ × ℂ | p.1 ≠ p.2} ∈ nhds (z i,z j) :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hzij
      filter_upwards [(hi.prodMk_nhds hj).eventually hne] with ε hε
      exact fun _ => hε
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hp i))] with ε hε
  intro i j hij
  exact Classical.not_not.mp (fun hne => hε i j hne hij)

/-- Equality on collision-free paired points determines the expectation even
when numerator or denominator coordinates coincide. -/
theorem expectedRatioFunction_eq_of_collisionFree_eq
    (μ ν : Measure AnchoredCountingState) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    {q : ℕ}
    (h : ∀ z : CMS.Point (q+q), CMS.CollisionFree z →
      (∀ j, SameOpenHalfPlane (z (Fin.castAdd q j)) (z (Fin.natAdd q j))) →
      expectedRatioFunction μ z = expectedRatioFunction ν z)
    (z : CMS.Point (q+q))
    (hz : ∀ j, SameOpenHalfPlane (z (Fin.castAdd q j)) (z (Fin.natAdd q j))) :
    expectedRatioFunction μ z = expectedRatioFunction ν z := by
  have hp (ε : ℝ) (j : Fin q) :
      SameOpenHalfPlane (separateRatioCoordinates z ε (Fin.castAdd q j))
        (separateRatioCoordinates z ε (Fin.natAdd q j)) := by
    simpa only [SameOpenHalfPlane,separateRatioCoordinates_im] using hz j
  have heq : (fun ε => expectedRatioFunction μ (separateRatioCoordinates z ε)) =ᶠ[
      nhdsWithin (0:ℝ) (Set.Ioi 0)] (fun ε => expectedRatioFunction ν (separateRatioCoordinates z ε)) :=
    (eventually_collisionFree_separateRatioCoordinates z).mono (fun ε hε => h _ hε (hp ε))
  have hlμ := (analyticAt_expectedRatioFunction μ ha hμ z hz).continuousAt.tendsto.comp
    (tendsto_separateRatioCoordinates z)
  have hlν := (analyticAt_expectedRatioFunction ν hb hν z hz).continuousAt.tendsto.comp
    (tendsto_separateRatioCoordinates z)
  exact tendsto_nhds_unique hlμ (hlν.congr' heq.symm)

/-- Collision-free CMS expectation identities determine the full anchored law. -/
theorem anchored_law_eq_of_collisionFree_ratio_expectations
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (h : ∀ q (z : CMS.Point (q+q)), CMS.CollisionFree z →
      (∀ j, SameOpenHalfPlane (z (Fin.castAdd q j)) (z (Fin.natAdd q j))) →
      expectedRatioFunction μ z = expectedRatioFunction ν z) : μ = ν := by
  apply anchored_law_eq_of_characteristic_ratio_expectations μ ν ha hb hμ hν
  intro q u v huv
  have hz : ∀ j, SameOpenHalfPlane (Fin.append u v (Fin.castAdd q j))
      (Fin.append u v (Fin.natAdd q j)) := by
    simpa only [Fin.append_left,Fin.append_right] using huv
  have hh := expectedRatioFunction_eq_of_collisionFree_eq μ ν ha hb hμ hν
    (h q) (Fin.append u v) hz
  simpa only [expectedRatioFunction_append,expectedCharacteristicRatios] using hh

/-- The same collision-free identities determine the underlying point-process law. -/
theorem counting_law_eq_of_collisionFree_ratio_expectations
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) μ)
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (h : ∀ q (z : CMS.Point (q+q)), CMS.CollisionFree z →
      (∀ j, SameOpenHalfPlane (z (Fin.castAdd q j)) (z (Fin.natAdd q j))) →
      expectedRatioFunction μ z = expectedRatioFunction ν z) :
    anchoredCountingLaw μ = anchoredCountingLaw ν :=
  congrArg anchoredCountingLaw
    (anchored_law_eq_of_collisionFree_ratio_expectations μ ν ha hb hμ hν h)

end PolynomialWigner
