import PolynomialWigner_Paper.PositiveTrace

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000

abbrev Indices (d : ℕ) := Fin (d+1) × Fin (d+1)
def coord (Q : InternalMatrix d) (i : Indices d) := regularCoordinate Q 0 i.1 i.2

omit [IsProbabilityMeasure μ] in
theorem coordinateBound (Q : InternalMatrix d) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ‖coord Q i‖ ≤ c := by
  refine ⟨1 + ∑ i, ‖coord Q i‖,by positivity,fun i => ?_⟩
  exact (Finset.single_le_sum (f:=fun i => ‖coord Q i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

omit [IsProbabilityMeasure μ] in
theorem windowBound (Q : InternalMatrix (Fintype.card κ)) (hn : 0 < N) (ω : Ω) :
    actualError S hp W E Q N ω ≤ 4*(N:ℝ)^(-(1:ℝ)/5) *
      ∑ i, positiveTrace W P E N (coord Q i) ω := by
  have he (A : InternalMatrix (Fintype.card κ)) :
      fullPhysicalLift (n:=Fin N) A = kronecker A 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [fullPhysicalLift_apply]
    change (if i=j then A a b else 0) = A a b * (if i=j then 1 else 0)
    split_ifs <;> simp
  let z := upper E (etaStar N)
  have him : z.im = etaStar N := by simp [z,upper]
  have hre : z.re = E := by simp [z,upper]
  have h := actualWindowError_le S hp (fun i => W.X N i ω) (W.hermitian N · ω) z Q hn him
  rw [hre] at h
  simp only [Indices,Fintype.sum_prod_type,positiveTrace,coord,he]
  exact h

omit [IsProbabilityMeasure μ] in
theorem actualError_nonneg (Q : InternalMatrix (Fintype.card κ)) (N : ℕ) (ω : Ω) :
    0 ≤ actualError S hp W E Q N ω := by
  unfold actualError windowError
  dsimp only
  apply Finset.sum_nonneg
  intro i _
  split
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

theorem actualErrorInt (Q : InternalMatrix (Fintype.card κ)) (N : ℕ) :
    Integrable (actualError S hp W E Q N) μ := by
  by_cases hn : N = 0
  · subst N
    have h0 : actualError S hp W E Q 0 = fun _ => 0 := by
      funext ω
      simp [actualError,windowError]
    rw [h0]
    exact integrable_zero _ _ _
  have hN := Nat.pos_of_ne_zero hn
  have hi : Integrable (fun ω => ∑ i, positiveTrace W P E N (coord Q i) ω) μ :=
    integrable_finset_sum _ (fun i _ => (positiveEstimate W P E hN _
      (starIntegrable S hp W E hN (coord Q i))).1)
  apply (hi.const_mul (4*(N:ℝ)^(-(1:ℝ)/5))).mono'
    (actualError_measurable S hp W E Q N).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (actualError_nonneg S hp W E Q N ω)]
  exact windowBound S hp W E Q hN ω

include hr in
theorem windowMean (ξ : ℝ) (hx : 0 < ξ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ N in atTop,
      (∫ ω, actualError S hp W E b.P N ω ∂μ) ≤ L*(N:ℝ)^(-(1:ℝ)/5+ξ) := by
  obtain ⟨r,h,K,H,_,hm⟩ := meanStrip S hp W E hr
  obtain ⟨c,hc,h⟩ := coordinateBound b.P
  obtain ⟨L,hl,ht⟩ := starEstimate W hr H hm hc hx
  let n := Fintype.card (Indices (Fintype.card κ))
  refine ⟨4*(n:ℝ)*L,by positivity,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with N ht hn
  have hq : b.P 0 0 ≠ 0 := fun hz => by simpa [hz] using b.sigma_pos
  have hs (i) := positiveEstimate W P E hn _ (starIntegrable S hp W E hn (coord b.P i))
  have hi := integrate_window _ (fun i => positiveTrace W P E N (coord b.P i)) (L*(N:ℝ)^ξ)
    (actualErrorInt S hp W E b.P N) (fun i => (hs i).1) (windowBound S hp W E b.P hn)
    (fun i => (hs i).2 _ (ht _ (h i) (regularCoordinate_regular b.P 0 i.1 i.2 hq)))
  apply hi.trans_eq
  rw [Real.rpow_add (by positivity : 0 < (N:ℝ))]
  unfold n
  ring

#print axioms actualErrorInt
#print axioms windowMean
end PolynomialWigner.Paper45
