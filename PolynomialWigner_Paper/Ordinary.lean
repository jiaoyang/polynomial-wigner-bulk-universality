import PolynomialWigner.PolynomialSchurOrdinaryLaw
import PolynomialWigner_Paper.PairTargets

/-! Theorem 4.1. The same event works for both signs, all points in the strip,
all blocks, and the partial trace. The block norm is the Euclidean operator norm. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Filter MeasureTheory
open scoped Topology
variable {d k : ℕ} {P : Pencil k d} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1300000

section Entries
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def maxEntry (A : InternalMatrix d) := ‖A‖

theorem maxEntry_ge (A : InternalMatrix d) (i j : Fin (d+1)) : ‖A i j‖ ≤ maxEntry A :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

theorem entryEstimate (D : DysonData P) (z : ℂ) {N : ℕ} (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) :
    maxEntry (P.physicalResolvent z X i j - if i=j then D.M z else 0) ≤
      P.entrywiseDysonError D z X := P.entry_error_le D z X i j
end Entries

open scoped Matrix.L2OpNorm

def blockConstant (d : ℕ) : ℝ :=
  ∑ i : Fin (d+1), ∑ j : Fin (d+1), ‖(Matrix.stdBasisMatrix i j 1 : InternalMatrix d)‖

theorem blockConstant_nonneg : 0 ≤ blockConstant d :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem opNorm_le (A : InternalMatrix d) : ‖A‖ ≤ blockConstant d * maxEntry A := by
  conv_lhs => rw [Matrix.matrix_eq_sum_stdBasisMatrix A]
  unfold blockConstant
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have he : Matrix.stdBasisMatrix i j (A i j) = A i j • (Matrix.stdBasisMatrix i j 1 : InternalMatrix d) := by
    rw [Matrix.smul_stdBasisMatrix,smul_eq_mul,mul_one]
  rw [he,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (maxEntry_ge A i j) (norm_nonneg _)

def OneLaw (W : WignerInput k β Ω μ) (D : DysonData P) (E r : ℝ) : Prop :=
  ∀ γ ε : ℝ, 0 < γ → γ ≤ 1 → 0 < ε →
    ∃ G : ℕ → Set Ω, (∀ N, MeasurableSet (G N)) ∧
      (∀ s : ℝ, 0 < s → ∀ᶠ N : ℕ in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal ((N:ℝ)^(-s))) ∧
      ∀ N, ∀ ω ∈ G N, ∀ z : ℂ, |z.re-E| ≤ r → (N:ℝ)^(γ-1) ≤ |z.im| → |z.im| ≤ 1 →
        (∀ i j, ‖P.physicalResolvent z (fun l => W.X N l ω) i j -
          (if i=j then D.M z else 0)‖ ≤ (N:ℝ)^ε / Real.sqrt ((N:ℝ)*|z.im|)) ∧
        ‖P.resolventMean z (fun l => W.X N l ω) - D.M z‖ ≤ (N:ℝ)^ε / ((N:ℝ)*|z.im|)

theorem jointEvent (W : WignerInput k β Ω μ) (D : DysonData P) (E r : ℝ)
    (he : SharpOrdinaryEntrywiseLaw W P D E r) (ha : OptimalAveragedStripLaw W P D E r) :
    OneLaw W D E r := by
  classical
  intro γ ε hg h1 heps
  let B := fun N : ℕ => {ω | ∃ z : ℂ, |z.re-E| ≤ r ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧
    (N:ℝ)^(ε/2)/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) <
      P.entrywiseDysonError D z (fun l => W.X N l ω)}
  let A := fun N : ℕ => {ω | ∃ z : ℂ, |z.re-E| ≤ r ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧
    (N:ℝ)^(ε/2)/((N:ℝ)*|z.im|) < maxEntry (P.resolventMean z (fun l => W.X N l ω)-D.M z)}
  let Ready := fun N : ℕ => blockConstant d * (N:ℝ)^(ε/2) ≤ (N:ℝ)^ε
  let G := fun N : ℕ => if Ready N then (toMeasurable μ (B N ∪ A N))ᶜ else ∅
  refine ⟨G,?_,?_,?_⟩
  · intro N
    unfold G
    split_ifs
    · exact (measurableSet_toMeasurable _ _).compl
    · exact MeasurableSet.empty
  · intro s hs
    have hs' : 0 < s + 1 := by linarith
    have hε : 0 < ε/2 := by positivity
    have hready : ∀ᶠ N in atTop, Ready N :=
      eventually_nat_rpow_mul_constant_le (by linarith : ε/2 < ε) (blockConstant d)
    filter_upwards [hready,he.signed_physicalTail hg h1 hε hs',ha γ hg h1 _ hε _ hs',
      eventually_ge_atTop 2] with N hr hb hav hn
    simp only [G,if_pos hr,compl_compl,measure_toMeasurable]
    exact (measure_union_le _ _).trans ((add_le_add hb hav).trans (two_polynomial_tails_le hn s))
  · intro N ω hω z hr hl hu
    have hc : Ready N := by
      by_contra h
      simp [G,h] at hω
    have hgood : ω ∉ B N ∪ A N :=
      fun h => (show ω ∉ toMeasurable μ (B N ∪ A N) by simpa [G,hc] using hω)
        (subset_toMeasurable μ _ h)
    have hb : P.entrywiseDysonError D z (fun l => W.X N l ω) ≤
        (N:ℝ)^(ε/2)/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) :=
      le_of_not_gt (fun h => hgood (Or.inl ⟨z,hr,hl,hu,h⟩))
    have hav : maxEntry (P.resolventMean z (fun l => W.X N l ω)-D.M z) ≤
        (N:ℝ)^(ε/2)/((N:ℝ)*|z.im|) :=
      le_of_not_gt (fun h => hgood (Or.inr ⟨z,hr,hl,hu,h⟩))
    have liftBound (M : InternalMatrix d) (t : ℝ) (ht : 0 ≤ t)
        (h : maxEntry M ≤ (N:ℝ)^(ε/2)/t) : ‖M‖ ≤ (N:ℝ)^ε/t := by
      apply (opNorm_le M).trans
      apply (mul_le_mul_of_nonneg_left h blockConstant_nonneg).trans
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hc ht
    refine ⟨fun i j => ?_,liftBound _ _ (by positivity) hav⟩
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    exact liftBound _ _ (by positivity) ((entryEstimate D z _ i j).trans hb)

theorem oneLaw {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : L.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hR : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃ r : ℝ, 0 < r ∧ OneLaw W (S.fockSchurRealization hp).dysonData E r := by
  obtain ⟨r,hr,he,ha⟩ := S.ordinary_local_laws hp W E hR
  exact ⟨r,hr,jointEvent W _ E r he ha⟩

#print axioms oneLaw
end PolynomialWigner.Paper45
