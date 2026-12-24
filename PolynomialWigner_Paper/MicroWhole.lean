import PolynomialWigner_Paper.MicroMoments

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {M ξ t : ℝ}

theorem capExists (P : Pencil k d) (M : ℝ) : ∃ L, M ≤ L ∧ ExprCap P L := by
  let K := ∑ i, 2 * ‖P.K i‖
  exact ⟨max M (max 1 (max (dimC d) K)),le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun a => (Finset.single_le_sum (f:=fun i => 2*‖P.K i‖) (fun _ _ => by positivity)
      (Finset.mem_univ a)).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem tailWhole (x : Fin N → ℝ) (hn : 0 < N)
    (hx : 0 < ξ) (ht : floorHeight N ξ ≤ t) {q : ℝ} (hq : 2 ≤ q) :
    (∑ i, if t < |x i-E| then 1/|x i-E|^q else 0) ≤ (N:ℝ)^(1+⌈q⌉₊) := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (N:ℝ) := by positivity
  have hi : (N:ℝ)⁻¹ ≤ t := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : -1 ≤ ξ-1)).trans ht
  have hq' : 0 ≤ q := by linarith
  calc
    _ ≤ ∑ _ : Fin N, (N:ℝ)^⌈q⌉₊ := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · have hh := hi.trans h.le
        have hu := one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by positivity) hh hq')
        rw [Real.inv_rpow h0.le,div_inv_eq_mul,one_mul] at hu
        exact hu.trans ((Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil q)).trans_eq
          (Real.rpow_natCast _ _))
      · positivity
    _ = _ := by simp [pow_add]

theorem firstWhole (x : Fin N → ℝ) (a : Near E M ξ N z) :
    (∑ i, 1/‖(x i:ℂ)-z‖) ≤ (N:ℝ)*(M*N) := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (denominator (x i) a.off).2.trans a.depth)

theorem inputWhole (W : WignerInput k β Ω μ) (hn : 0 < N) (ω : Ω) (i : Fin k) :
    ‖W.X N i ω‖ ≤ scaledEntryEnvelope N (W.entryTuple N ω) ∧
    ∀ a b, ‖W.X N i ω a b‖ ≤ scaledEntryEnvelope N (W.entryTuple N ω) := by
  letI : NeZero N := ⟨hn.ne'⟩
  have ht := embeddedInput_l2ActionBound_entryEnvelope (W.entryTuple N ω)
    (Function.Embedding.refl (Fin N)) i
  simp only [embeddedInput,Function.Embedding.refl_apply,Matrix.submatrix_id_id,
    W.hermitianMatricesFromEntries_entryTuple] at ht
  have hp := zero_le_one.trans (scaledEntryEnvelope_one_le hn (W.entryTuple N ω))
  exact ⟨l2OpNorm_le_of_action _ _ hp ht,ht.entry_norm_le hp⟩

theorem inverseWhole {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ s : ℕ, ∀ N : ℕ, 0 < N → ∀ ω : Ω, ∀ z : ℂ, z.im ≠ 0 →
      |z.im| ≤ 1 → 1/|z.im| ≤ M*N →
      let X := fun i => W.X N i ω
      let u := B * scaledEntryEnvelope N (W.entryTuple N ω)^s
      (∀ i j, ‖P.physicalResolvent z X i j‖ ≤ u) ∧ ‖P.resolventMean z X‖ ≤ u := by
  obtain ⟨L,hl,hL⟩ := capExists P M
  obtain ⟨B,hb,s,hs⟩ := microGrowth S hp hL 0
  let d := Fintype.card κ
  have hd := blockConstant_nonneg (d:=d)
  refine ⟨blockConstant d*B,by positivity,s,?_⟩
  intro N hn ω z hz hu he X u
  have hx := zero_le_one.trans (scaledEntryEnvelope_one_le hn (W.entryTuple N ω))
  have h (i j) : ‖P.physicalResolvent z X i j‖ ≤ u := by
    apply (opNorm_le _).trans
    unfold u
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd
    apply maxEntry_le_of_bound _ _ (by positivity)
    intro a b
    have ht := hs N hn _ (.entry z hz hu (he.trans (mul_le_mul_of_nonneg_right hl
      (Nat.cast_nonneg N))) (a,i) (b,j)) (W.entryTuple N ω)
    rw [entryAtom,atomG,W.hermitianMatricesFromEntries_entryTuple] at ht
    exact ht
  exact ⟨h,meanBound _ (by unfold u; positivity) h⟩

#print axioms inverseWhole
end PolynomialWigner.Paper45
