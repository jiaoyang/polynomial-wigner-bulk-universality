import PolynomialWigner.CMS.EqualHeightSuppression

/-! A bounded observable cannot contain a positive-degree dominant branch on
an equal-height ray. This is the coefficient comparison in Section 6.3. -/
noncomputable section
open scoped Topology BigOperators
open Filter
namespace PolynomialWigner.CMS

theorem equalHeightDegree_pos_of_imbalanced {q : ℕ} (ε η : Fin q → Sign)
    (hne : signCount ε false ≠ signCount η true) : 0 < equalHeightDegree ε η := by
  have he := equalHeightDegree_eq_square ε η
  have hdiff : (signCount ε false:ℤ)-(signCount η true:ℤ) ≠ 0 := by
    exact sub_ne_zero.mpr (fun h => hne (by exact_mod_cast h))
  have hp := sq_pos_of_ne_zero hdiff
  omega

theorem tendsto_equalHeight_normalized_branch {q : ℕ} (ξ ζ : Fin q → ℝ)
    (ε η τ : Fin q → Sign) (hξζ : Function.Injective (Fin.append ξ ζ)) :
    Tendsto (fun R : ℝ =>
      originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R)/
        (R:ℂ)^equalHeightDegree ε η) atTop
      (nhds (if τ = ε then equalHeightLeadingCoefficient ξ ζ ε η else 0)) := by
  by_cases ht : τ = ε
  · subst τ
    simpa only [if_pos rfl] using tendsto_equalHeight_dominant_branch ξ ζ ε η hξζ
  · simp only [if_neg ht]
    have h := (tendsto_equalHeight_competing_branch ξ ζ ε η τ hξζ ht).mul
      (tendsto_complex_real_inv_atTop.pow (equalHeightDegree ε η))
    simpa only [zero_mul,div_eq_mul_inv,inv_pow] using h

/-- Any bounded function with a finite fixed-denominator expansion has zero
coefficient at every unbalanced numerator sign pattern. -/
theorem unbalanced_coefficient_eq_zero_of_bounded_ray {q : ℕ}
    (ξ ζ : Fin q → ℝ) (ε η : Fin q → Sign)
    (hξζ : Function.Injective (Fin.append ξ ζ))
    (c : (Fin q → Sign) → ℂ) (F : ℝ → ℂ)
    (hexp : ∀ᶠ R in atTop, F R = ∑ τ, c τ*
      originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R))
    (hbound : ∃ C : ℝ, ∀ᶠ R in atTop, ‖F R‖ ≤ C)
    (hne : signCount ε false ≠ signCount η true) : c ε = 0 := by
  have hk := equalHeightDegree_pos_of_imbalanced ε η hne
  have hi : Tendsto (fun R : ℝ => ((R:ℂ)⁻¹)^equalHeightDegree ε η) atTop (nhds (0:ℂ)) := by
    simpa only [zero_pow (Nat.ne_of_gt hk)] using
      tendsto_complex_real_inv_atTop.pow (equalHeightDegree ε η)
  have hzero : Tendsto (fun R : ℝ => F R/(R:ℂ)^equalHeightDegree ε η) atTop (nhds (0:ℂ)) := by
    obtain ⟨C,hC⟩ := hbound
    apply squeeze_zero_norm' _ (show Tendsto (fun R : ℝ => C*‖((R:ℂ)⁻¹)^equalHeightDegree ε η‖) atTop (nhds 0) by
      simpa only [norm_zero,mul_zero] using hi.norm.const_mul C)
    filter_upwards [hC] with R hR
    simpa only [div_eq_mul_inv,norm_mul,inv_pow] using
      mul_le_mul_of_nonneg_right hR (norm_nonneg (((R:ℂ)⁻¹)^equalHeightDegree ε η))
  have hsum : Tendsto (fun R : ℝ => ∑ τ, c τ*
      (originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R)/
        (R:ℂ)^equalHeightDegree ε η)) atTop
      (nhds (c ε*equalHeightLeadingCoefficient ξ ζ ε η)) := by
    have h := tendsto_finset_sum Finset.univ
      (fun τ _ => (tendsto_equalHeight_normalized_branch ξ ζ ε η τ hξζ).const_mul (c τ))
    simpa only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h
  have heq : (fun R : ℝ => F R/(R:ℂ)^equalHeightDegree ε η) =ᶠ[atTop]
      (fun R : ℝ => ∑ τ, c τ*
        (originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R)/
          (R:ℂ)^equalHeightDegree ε η)) := by
    filter_upwards [hexp] with R hR
    rw [hR,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro τ _
    exact mul_div_assoc _ _ _
  have hlim := tendsto_nhds_unique (hsum.congr' heq.symm) hzero
  exact (mul_eq_zero.mp hlim).resolve_right (equalHeightLeadingCoefficient_ne_zero ξ ζ ε η)

theorem equalHeightDegree_eq_zero_of_balanced {q : ℕ} (ε η : Fin q → Sign)
    (hbalance : signCount ε false = signCount η true) : equalHeightDegree ε η = 0 := by
  have he := equalHeightDegree_eq_square ε η
  rw [hbalance,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at he
  exact_mod_cast he

/-- For balanced signs, the actual ray limit fixes the coefficient uniquely. -/
theorem balanced_coefficient_eq_of_ray_limit {q : ℕ}
    (ξ ζ : Fin q → ℝ) (ε η : Fin q → Sign)
    (hξζ : Function.Injective (Fin.append ξ ζ))
    (c : (Fin q → Sign) → ℂ) (F : ℝ → ℂ) (L : ℂ)
    (hexp : ∀ᶠ R in atTop, F R = ∑ τ, c τ*
      originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R))
    (hlimit : Tendsto F atTop (nhds L))
    (hbalance : signCount ε false = signCount η true) :
    c ε = L/equalHeightLeadingCoefficient ξ ζ ε η := by
  have hbranch (τ : Fin q → Sign) : Tendsto (fun R : ℝ =>
      originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R))
      atTop (nhds (if τ = ε then equalHeightLeadingCoefficient ξ ζ ε η else 0)) := by
    simpa only [equalHeightDegree_eq_zero_of_balanced ε η hbalance,pow_zero,div_one] using
      tendsto_equalHeight_normalized_branch ξ ζ ε η τ hξζ
  have hsum : Tendsto (fun R : ℝ => ∑ τ, c τ*
      originalBranch (n := q) (m := q) (Fin.append τ η) (equalHeightRay ξ ζ ε η R))
      atTop (nhds (c ε*equalHeightLeadingCoefficient ξ ζ ε η)) := by
    have h := tendsto_finset_sum Finset.univ (fun τ _ => (hbranch τ).const_mul (c τ))
    simpa only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h
  apply (eq_div_iff (equalHeightLeadingCoefficient_ne_zero ξ ζ ε η)).mpr
  exact tendsto_nhds_unique (hsum.congr' (hexp.mono (fun _ h => h.symm))) hlimit

end PolynomialWigner.CMS
