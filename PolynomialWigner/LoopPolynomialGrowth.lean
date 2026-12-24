import PolynomialWigner.Integrability

/-! Uniform rough bounds for the finite loop polynomial. These deterministic
polynomial bounds are used only on exceptional events, before any microscopic
moment estimate has been proved. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem norm_loopIntegrand_of_bounds {N n : ℕ} (β : Beta) (x : Fin N → ℝ)
    (center : ℝ) (w : ℂ) (aux : Fin n → ℂ) (A : ℝ) (hA : 1≤A)
    (hs : ‖microscopicResolvent x center w‖≤A)
    (haux : ∀ j,‖microscopicResolvent x center (aux j)‖≤A)
    (hd : ‖resolventDerivative x w‖≤A^2)
    (hi : ∀ j,‖interaction x w (aux j)‖≤A^3) :
    ‖loopIntegrand β x center w aux‖≤(3+2*(n:ℝ))*A^(n+3) := by
  classical
  have hA0 : 0≤A := zero_le_one.trans hA
  have hA2 : 1≤A^2 := one_le_pow₀ hA
  have hp (s : Finset (Fin n)) :
      ‖∏ j∈s,microscopicResolvent x center (aux j)‖≤A^n := by
    rw [norm_prod]
    calc
      _ ≤ ∏ j∈s,A := Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => haux j)
      _ = A^s.card := by simp
      _ ≤ A^n := pow_le_pow_right₀ hA (by simpa using Finset.card_le_card (Finset.subset_univ s))
  have hc : ‖(2-β.value)/β.value‖≤1 := by cases β <;> norm_num [Beta.value]
  have hc' : ‖2/β.value‖≤2 := by cases β <;> norm_num [Beta.value]
  have hfirst : ‖((2-β.value)/β.value)*resolventDerivative x w+
      microscopicResolvent x center w^2+1‖≤3*A^2 := by
    calc
      _ ≤ ‖((2-β.value)/β.value)*resolventDerivative x w‖+
          ‖microscopicResolvent x center w^2‖+1 := by
        have hh := add_le_add_right (norm_add_le
          (((2-β.value)/β.value)*resolventDerivative x w)
          (microscopicResolvent x center w^2)) ‖(1:ℂ)‖
        exact (norm_add_le _ _).trans (by simpa only [norm_one] using hh)
      _ ≤ 1*A^2+A^2+1 := by
        simp only [norm_mul,norm_pow]
        exact add_le_add_right (add_le_add (mul_le_mul hc hd (norm_nonneg _) (by norm_num))
          (pow_le_pow_left₀ (norm_nonneg _) hs 2)) 1
      _ ≤ 3*A^2 := by linarith
  have hinter : ‖∑ j,interaction x w (aux j)*
      excludedProduct (fun b => microscopicResolvent x center (aux b)) j‖≤(n:ℝ)*(A^3*A^n) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j : Fin n,A^3*A^n := Finset.sum_le_sum (fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hi j) (hp (Finset.univ.erase j)) (norm_nonneg _) (pow_nonneg hA0 3))
      _ = _ := by simp
  unfold loopIntegrand
  apply (norm_add_le _ _).trans
  calc
    _ ≤ (3*A^2)*A^n+2*((n:ℝ)*(A^3*A^n)) := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul hfirst (hp Finset.univ) (norm_nonneg _) (by positivity))
        (mul_le_mul hc' hinter (norm_nonneg _) (by norm_num))
    _ ≤ (3*A^3)*A^n+2*((n:ℝ)*(A^3*A^n)) := by
      have h23 : A^2≤A^3 := pow_le_pow_right₀ hA (by omega)
      gcongr
    _ = _ := by rw [pow_add]; ring

theorem norm_loopIntegrand_of_reciprocal_bound {N n : ℕ} (β : Beta)
    (x : Fin N → ℝ) (center : ℝ) (w : ℂ) (aux : Fin n → ℂ)
    (C : ℝ) (hC : 1≤C) (hcenter : |center|≤C)
    (hw : ∀ i,‖((x i:ℂ)-w)⁻¹‖≤C)
    (haux : ∀ j i,‖((x i:ℂ)-aux j)⁻¹‖≤C) :
    ‖loopIntegrand β x center w aux‖≤
      ((3+2*(n:ℝ))*C^(n+3))*((N:ℝ)+1)^(n+3) := by
  let A := C*((N:ℝ)+1)
  have hC0 : 0≤C := zero_le_one.trans hC
  have hA : 1≤A := one_le_mul_of_one_le_of_one_le hC (by linarith [(Nat.cast_nonneg N : (0:ℝ)≤N)])
  have hs (v : ℂ) (hv : ∀ i,‖((x i:ℂ)-v)⁻¹‖≤C) :
      ‖microscopicResolvent x center v‖≤A := by
    apply (norm_sub_le _ _).trans
    have hsum : ‖∑ i,((x i:ℂ)-v)⁻¹‖≤(N:ℝ)*C := by
      exact (norm_sum_le _ _).trans (by simpa using
        (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv i)))
    exact (add_le_add hsum (by simpa using hcenter)).trans_eq (by dsimp [A]; ring)
  have hd : ‖resolventDerivative x w‖≤A^2 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i : Fin N,C^2 := Finset.sum_le_sum (fun i _ => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw i) 2)
      _ = (N:ℝ)*C^2 := by simp
      _ ≤ ((N:ℝ)+1)^2*C^2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (N:ℝ)]) (sq_nonneg C)
      _ = A^2 := by dsimp [A]; ring
  have hi (j : Fin n) : ‖interaction x w (aux j)‖≤A^3 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i : Fin N,C^3 := Finset.sum_le_sum (fun i _ => by
        rw [norm_mul,norm_pow]
        exact (mul_le_mul (hw i) (pow_le_pow_left₀ (norm_nonneg _) (haux j i) 2)
          (by positivity) hC0).trans_eq (by ring))
      _ = (N:ℝ)*C^3 := by simp
      _ ≤ ((N:ℝ)+1)^3*C^3 := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (N:ℝ),pow_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) 3]) (pow_nonneg hC0 3)
      _ = A^3 := by dsimp [A]; ring
  exact (norm_loopIntegrand_of_bounds β x center w aux A hA (hs w hw)
    (fun j => hs (aux j) (haux j)) hd hi).trans_eq (by dsimp [A]; rw [mul_pow]; ring)

theorem compact_loopIntegrand_polynomial_bound {n : ℕ} (β : Beta) (center : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hoff : ∀ w∈K,w.im≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ N (x : Fin N → ℝ) w,w∈K → ∀ aux : Fin n → ℂ,
      (∀ j,aux j∈K) → ‖loopIntegrand β x center w aux‖≤C*((N:ℝ)+1)^(n+3) := by
  have hc : ContinuousOn (fun z : ℂ => 1/|z.im|) K :=
    continuousOn_const.div Complex.continuous_im.abs.continuousOn
      (fun z hz => abs_ne_zero.mpr (hoff z hz))
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn hc).bddAbove
  let C := 1+|B|+|center|
  have hC : 1≤C := by dsimp [C]; linarith [abs_nonneg B,abs_nonneg center]
  have hcenter : |center|≤C := by dsimp [C]; linarith [abs_nonneg B]
  have hBC : B≤C := by dsimp [C]; linarith [le_abs_self B,abs_nonneg center]
  refine ⟨(3+2*(n:ℝ))*C^(n+3),by positivity,?_⟩
  intro N x w hw aux haux
  apply norm_loopIntegrand_of_reciprocal_bound β x center w aux C hC hcenter
  · intro i
    exact (norm_reciprocal_le_im (x i) (hoff w hw)).trans
      ((hB ⟨w,hw,rfl⟩).trans hBC)
  · intro j i
    exact (norm_reciprocal_le_im (x i) (hoff _ (haux j))).trans
      ((hB ⟨aux j,haux j,rfl⟩).trans hBC)

end PolynomialWigner
