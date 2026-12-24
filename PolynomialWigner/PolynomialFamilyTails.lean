import PolynomialWigner.Stochastic

/-! A uniform pointwise overwhelming tail remains overwhelming for every
polynomial-size deterministic family. No independence is used. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem polynomial_family_union_tail
    (ι : ℕ → Type*) [∀N,Fintype (ι N)] (G : ∀N,ι N→Set Ω)
    (b : ℕ) (K : ℝ) (hK : 0≤K)
    (hcard : ∀ᶠ N : ℕ in atTop,(Fintype.card (ι N):ℝ)≤K*(N+1:ℝ)^b)
    (htail : ∀s : ℝ,0<s → ∀ᶠ N : ℕ in atTop,∀u,μ (G N u)≤ENNReal.ofReal ((N+1:ℝ)^(-s)))
    {D : ℝ} (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,μ (⋃u,G N u)≤ENNReal.ofReal ((N+1:ℝ)^(-D)) := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge K
  filter_upwards [hcard,htail (D+b+1) (by positivity),eventually_ge_atTop n₀]
    with N hc ht hn
  have hnpos : (0:ℝ)<N+1 := by positivity
  have hKn : K≤N+1 := hn₀.trans (by exact_mod_cast (Nat.le_succ_of_le hn))
  calc
    _ ≤ ∑'u,μ (G N u) := measure_iUnion_le _
    _ = ∑u,μ (G N u) := tsum_fintype _
    _ ≤ ∑_u : ι N,ENNReal.ofReal ((N+1:ℝ)^(-(D+b+1))) := Finset.sum_le_sum (fun u _=>ht u)
    _ = ENNReal.ofReal ((Fintype.card (ι N):ℝ)*(N+1:ℝ)^(-(D+b+1))) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((K*(N+1:ℝ)^b)*(N+1:ℝ)^(-(D+b+1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))
    _ ≤ ENNReal.ofReal (((N+1:ℝ)*(N+1:ℝ)^b)*(N+1:ℝ)^(-(D+b+1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKn (by positivity)) (by positivity))
    _ = ENNReal.ofReal ((N+1:ℝ)^(-D)) := by
      congr 1
      have he : (N+1:ℝ)*(N+1:ℝ)^b=(N+1:ℝ)^((b:ℝ)+1) := by
        rw [Real.rpow_add hnpos,Real.rpow_natCast,Real.rpow_one]
        ring
      rw [he,←Real.rpow_add hnpos]
      congr 1
      ring

theorem polynomial_family_union_tail_uniform
    {κ : ℕ → Type*} (ι : ℕ → Type*) [∀N,Fintype (ι N)] (G : ∀N,κ N→ι N→Set Ω)
    (b : ℕ) (K : ℝ) (hK : 0≤K)
    (hcard : ∀ᶠ N : ℕ in atTop,(Fintype.card (ι N):ℝ)≤K*(N+1:ℝ)^b)
    (htail : ∀s : ℝ,0<s → ∀ᶠ N : ℕ in atTop,∀v u,μ (G N v u)≤ENNReal.ofReal ((N+1:ℝ)^(-s)))
    {D : ℝ} (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,∀v,μ (⋃u,G N v u)≤ENNReal.ofReal ((N+1:ℝ)^(-D)) := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge K
  filter_upwards [hcard,htail (D+b+1) (by positivity),eventually_ge_atTop n₀]
    with N hc ht hn
  intro v
  have hnpos : (0:ℝ)<N+1 := by positivity
  have hKn : K≤N+1 := hn₀.trans (by exact_mod_cast (Nat.le_succ_of_le hn))
  calc
    _ ≤ ∑'u,μ (G N v u) := measure_iUnion_le _
    _ = ∑u,μ (G N v u) := tsum_fintype _
    _ ≤ ∑_u : ι N,ENNReal.ofReal ((N+1:ℝ)^(-(D+b+1))) := Finset.sum_le_sum (fun u _=>ht v u)
    _ = ENNReal.ofReal ((Fintype.card (ι N):ℝ)*(N+1:ℝ)^(-(D+b+1))) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((K*(N+1:ℝ)^b)*(N+1:ℝ)^(-(D+b+1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))
    _ ≤ ENNReal.ofReal (((N+1:ℝ)*(N+1:ℝ)^b)*(N+1:ℝ)^(-(D+b+1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKn (by positivity)) (by positivity))
    _ = ENNReal.ofReal ((N+1:ℝ)^(-D)) := by
      congr 1
      have he : (N+1:ℝ)*(N+1:ℝ)^b=(N+1:ℝ)^((b:ℝ)+1) := by
        rw [Real.rpow_add hnpos,Real.rpow_natCast,Real.rpow_one]
        ring
      rw [he,←Real.rpow_add hnpos]
      congr 1
      ring

end PolynomialWigner
