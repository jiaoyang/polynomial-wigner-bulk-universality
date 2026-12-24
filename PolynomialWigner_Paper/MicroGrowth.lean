import PolynomialWigner_Paper.MicroExpr

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {M L : ℝ} {n : ℕ} {f : Config k N → ℂ}

theorem depthBound (hl : 2 ≤ L) (n : ℕ) : L ≤ L^(2^n) :=
  le_self_pow₀ (by linarith) (by positivity)

theorem MicroExpr.bound (hn : 0 < N) (h : ExprCap P M)
    (x : Config k N) (hl : 2 ≤ L) (hm : M*N ≤ L)
    (ha : ∀ z : ℂ, z.im ≠ 0 → |z.im| ≤ 1 → 1/|z.im| ≤ M*N →
      ∀ i j, ‖entryAtom P z i j x‖ ≤ L) (a : MicroExpr P M n f) :
    ‖f x‖ ≤ L^(2^n) := by
  have hl' : 1 ≤ L := by linarith
  have hm' := zero_le_one.trans h.one
  have hpow (n : ℕ) : L^(2^(n+1)) = L^(2^n)*L^(2^n) := by
    rw [pow_succ 2 n,pow_mul,sq]
  induction a with
  | const a hc =>
    simpa using hc.trans ((le_mul_of_one_le_right hm' (by exact_mod_cast hn : 1 ≤ (N:ℝ))).trans hm)
  | entry z hz hs he i j => simpa using ha z hz hs he i j
  | up _ ht ih => exact ih.trans (pow_le_pow_right₀ hl' (Nat.pow_le_pow_right (by decide) ht))
  | @add n f g _ _ i j =>
    rw [hpow]
    apply ((norm_add_le _ _).trans (add_le_add i j)).trans
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (hl.trans (depthBound hl n)) ((norm_nonneg _).trans i)
  | mul _ _ i j =>
    rw [hpow,norm_mul]
    exact mul_le_mul i j (norm_nonneg _) ((norm_nonneg _).trans i)
  | conj _ i =>
    rw [norm_star]
    exact i.trans (pow_le_pow_right₀ hl' (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  | @sum ι _ n F hc _ ih =>
    rw [hpow]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => ih i)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((hc.trans hm).trans (depthBound hl n))
      (pow_nonneg (zero_le_one.trans hl') _)

open CutoffPolynomialBound
theorem microGrowth {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (h : ExprCap P M) (n : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ s : ℕ, ∀ N : ℕ, 0 < N → ∀ f : Config k N → ℂ,
      MicroExpr P M n f → ∀ x, ‖f x‖ ≤ b * scaledEntryEnvelope N x ^ s := by
  let D := polynomialBlockL2Constant S.backgroundPolynomial
  let V := polynomialBlockL2Constant S.liftPolynomial
  let L := fun R => 2 + M*R + 2*(D R+(V R)^2)*(M*R)
  have hd := polynomialBlockL2Constant_cutoffPolynomialBound S.backgroundPolynomial
  have hv := polynomialBlockL2Constant_cutoffPolynomialBound S.liftPolynomial
  have ht := (const M).mul growthId
  have hb : CutoffPolynomialBound L :=
    ((const 2).add ht).add (((const 2).mul (hd.add (hv.pow 2))).mul ht)
  obtain ⟨b,hb',s,hs⟩ := hb.pow (2^n)
  refine ⟨b,hb',s,?_⟩
  intro N hn f hf x
  letI : NeZero N := ⟨hn.ne'⟩
  let X := hermitianMatricesFromEntries x
  let R := scaledEntryEnvelope N x
  have hr : 1 ≤ R := scaledEntryEnvelope_one_le hn x
  have hm := mul_le_mul_of_nonneg_left (natCast_le_scaledEntryEnvelope x)
    (zero_le_one.trans h.one)
  have h0 : 0 ≤ M*R := mul_nonneg (zero_le_one.trans h.one) (zero_le_one.trans hr)
  have hx : ∀ r, ‖X r‖ ≤ R := by
    intro r
    apply l2OpNorm_le_of_action _ _ (zero_le_one.trans hr)
    have hh := embeddedInput_l2ActionBound_entryEnvelope x (Function.Embedding.refl (Fin N)) r
    simpa only [embeddedInput,Function.Embedding.refl_apply,Matrix.submatrix_id_id,X,R] using hh
  have hd' : 0 ≤ D R := polynomialBlockL2Constant_nonneg _ _
  have hv' : 0 ≤ V R := polynomialBlockL2Constant_nonneg _ _
  have h1 : 2 ≤ L R := by
    unfold L
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right h0) (by positivity)
  have h2 : M*N ≤ L R := hm.trans ((le_add_of_nonneg_left (by norm_num : (0:ℝ)≤2)).trans
    (le_add_of_nonneg_right (by positivity)))
  apply le_trans _ ((le_abs_self _).trans (hs R hr))
  apply hf.bound hn h x h1 h2
  intro z hz hu hl i j
  have hX := hermitianMatricesFromEntries_hermitian x
  have hD : L2ActionBound (S.schurBackground X) (D R) :=
    l2ActionBound_evalPolynomialMatrix S.backgroundPolynomial X R hr hx
  have hV : L2ActionBound (S.schurLift X) (V R) := S.schurLift_l2_bound X R hr hx
  have ht := l2ActionBound_schur_resolvent _ _ _ (hp N X hX) z.re z.im (abs_pos.mpr hz) hu
    _ _ hd' hv' hD hV (hV.conjTranspose hv')
  unfold schurHermitianResolvent at ht
  rw [Complex.re_add_im,← S.schur_decomposition hp X hX z hz] at ht
  apply (ht.entry_norm_le (by positivity) i j).trans
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (hl.trans hm) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

#print axioms microGrowth
end PolynomialWigner.Paper45
