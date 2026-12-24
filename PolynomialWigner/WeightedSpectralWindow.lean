import PolynomialWigner.OverlapCoefficientApproximation

/-! Finite inner/outer spectral allocation for Proposition 4.7. Row and
column coefficient sums control the exterior energy, while actual inner
coefficient approximations control the mesoscopic window. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact bilinear spectral sum occurring in the contraction identities. -/
def weightedSpectralKernel (c : ι → ι → ℂ) (f g : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, f i*g j*c i j

/-- Finite Schur test, with the constants provided by the actual global
row and column overlap energies. -/
theorem weightedSpectralKernel_norm_le (c : ι → ι → ℂ) (f g : ι → ℂ)
    (C : ℝ) (hC : 0≤C)
    (hrow : ∀ i, ∑ j, ‖c i j‖≤C) (hcol : ∀ j, ∑ i, ‖c i j‖≤C) :
    ‖weightedSpectralKernel c f g‖≤C*Real.sqrt (∑ i, ‖f i‖^2)*Real.sqrt (∑ j, ‖g j‖^2) := by
  have he (i j : ι) :
      (Real.sqrt ‖c i j‖*‖f i‖)*(Real.sqrt ‖c i j‖*‖g j‖)=‖f i‖*‖g j‖*‖c i j‖ := by
    calc
      _ = (Real.sqrt ‖c i j‖)^2*‖f i‖*‖g j‖ := by ring
      _ = _ := by rw [Real.sq_sqrt (norm_nonneg (c i j))]; ring
  have hf : (∑ ij : ι × ι, (Real.sqrt ‖c ij.1 ij.2‖*‖f ij.1‖)^2)≤C*∑ i, ‖f i‖^2 := by
    simp only [mul_pow,Real.sq_sqrt (norm_nonneg _),Fintype.sum_prod_type]
    calc
      _ = ∑ i, (∑ j, ‖c i j‖)*‖f i‖^2 := by simp only [Finset.sum_mul]
      _ ≤ ∑ i, C*‖f i‖^2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hg : (∑ ij : ι × ι, (Real.sqrt ‖c ij.1 ij.2‖*‖g ij.2‖)^2)≤C*∑ j, ‖g j‖^2 := by
    simp only [mul_pow,Real.sq_sqrt (norm_nonneg _),Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, ‖c i j‖)*‖g j‖^2 := by simp only [Finset.sum_mul]
      _ ≤ ∑ j, C*‖g j‖^2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι))
    (fun ij => Real.sqrt ‖c ij.1 ij.2‖*‖f ij.1‖)
    (fun ij => Real.sqrt ‖c ij.1 ij.2‖*‖g ij.2‖)
  have heq : (∑ ij : ι × ι, (Real.sqrt ‖c ij.1 ij.2‖*‖f ij.1‖)*
      (Real.sqrt ‖c ij.1 ij.2‖*‖g ij.2‖)) = ∑ i,∑ j, ‖f i‖*‖g j‖*‖c i j‖ := by
    simp_rw [he]
    exact Fintype.sum_prod_type _
  rw [heq] at hcs
  calc
    _ ≤ ∑ i,∑ j, ‖f i‖*‖g j‖*‖c i j‖ := by
      unfold weightedSpectralKernel
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      simpa only [norm_mul] using norm_sum_le (Finset.univ) (fun j => f i*g j*c i j)
    _ ≤ Real.sqrt (C*∑ i, ‖f i‖^2)*Real.sqrt (C*∑ j, ‖g j‖^2) :=
      hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul hC,Real.sqrt_mul hC]
      calc
        _ = (Real.sqrt C)^2*Real.sqrt (∑ i, ‖f i‖^2)*Real.sqrt (∑ j, ‖g j‖^2) := by ring
        _ = _ := by rw [Real.sq_sqrt hC]

/-- Restriction of a spectral denominator family to a finite window. -/
def spectralWindowPart (s : Finset ι) (f : ι → ℂ) (i : ι) : ℂ :=
  if i∈s then f i else 0

/-- The centered kernel removes precisely the predicted scalar diagonal. -/
def centeredSpectralCoefficient (c : ι → ι → ℂ) (c₀ : ℂ) (i j : ι) : ℂ :=
  c i j - if i=j then c₀ else 0

theorem centeredSpectralKernel_eq (c : ι → ι → ℂ) (c₀ : ℂ) (f g : ι → ℂ) :
    weightedSpectralKernel (centeredSpectralCoefficient c c₀) f g =
      weightedSpectralKernel c f g-c₀*∑ i, f i*g i := by
  simp only [weightedSpectralKernel,centeredSpectralCoefficient,mul_sub,mul_ite,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Centering adds only the fixed diagonal coefficient to each row budget. -/
theorem centeredSpectralCoefficient_row_bound (c : ι → ι → ℂ) (c₀ : ℂ) (C : ℝ)
    (hrow : ∀ i, ∑ j, ‖c i j‖≤C) (i : ι) :
    ∑ j, ‖centeredSpectralCoefficient c c₀ i j‖≤C+‖c₀‖ := by
  calc
    _ ≤ ∑ j, (‖c i j‖+‖if i=j then c₀ else 0‖) :=
      Finset.sum_le_sum fun j _ => norm_sub_le _ _
    _ = (∑ j, ‖c i j‖)+‖c₀‖ := by simp [Finset.sum_add_distrib,apply_ite norm]
    _ ≤ _ := add_le_add_right (hrow i) _

/-- Centering has the same fixed cost in the column budget. -/
theorem centeredSpectralCoefficient_column_bound (c : ι → ι → ℂ) (c₀ : ℂ) (C : ℝ)
    (hcol : ∀ j, ∑ i, ‖c i j‖≤C) (j : ι) :
    ∑ i, ‖centeredSpectralCoefficient c c₀ i j‖≤C+‖c₀‖ := by
  calc
    _ ≤ ∑ i, (‖c i j‖+‖if i=j then c₀ else 0‖) :=
      Finset.sum_le_sum fun i _ => norm_sub_le _ _
    _ = (∑ i, ‖c i j‖)+‖c₀‖ := by simp [Finset.sum_add_distrib,apply_ite norm]
    _ ≤ _ := add_le_add_right (hcol j) _

/-- Splitting the two labels allocates the exterior to one tail at a time. -/
theorem weightedSpectralKernel_window_split (c : ι → ι → ℂ) (f g : ι → ℂ) (s : Finset ι) :
    weightedSpectralKernel c f g =
      weightedSpectralKernel c (spectralWindowPart s f) (spectralWindowPart s g)+
      weightedSpectralKernel c (spectralWindowPart (Finset.univ\s) f) g+
      weightedSpectralKernel c (spectralWindowPart s f) (spectralWindowPart (Finset.univ\s) g) := by
  simp only [weightedSpectralKernel,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i∈s <;> by_cases hj : j∈s <;> simp [spectralWindowPart,hi,hj]

/-- Inner coefficients use their small diagonal and off-diagonal errors. -/
theorem weightedSpectralKernel_inner_bound (c : ι → ι → ℂ) (f g : ι → ℂ)
    (s : Finset ι) (e₁ e₂ : ℝ) (he₁ : 0≤e₁) (he₂ : 0≤e₂)
    (hinner : ∀ i∈s, ∀ j∈s, ‖c i j‖ ≤ (if i=j then e₁ else e₂)) :
    ‖weightedSpectralKernel c (spectralWindowPart s f) (spectralWindowPart s g)‖≤
      e₁*(∑ i, ‖f i‖*‖g i‖)+e₂*(∑ i, ‖f i‖)*(∑ j, ‖g j‖) := by
  have hp (i j : ι) :
      ‖spectralWindowPart s f i*spectralWindowPart s g j*c i j‖≤
        (if i=j then e₁*‖f i‖*‖g i‖ else 0)+e₂*‖f i‖*‖g j‖ := by
    by_cases hi : i∈s
    · by_cases hj : j∈s
      · simp only [spectralWindowPart,if_pos hi,if_pos hj,norm_mul]
        have hh := hinner i hi j hj
        by_cases hij : i=j
        · subst j
          simp only [if_pos rfl,if_true] at hh ⊢
          calc
            _ ≤ ‖f i‖*‖g i‖*e₁ := mul_le_mul_of_nonneg_left hh (by positivity)
            _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg he₂ (norm_nonneg (f i))) (norm_nonneg (g i))]
        · simp only [if_neg hij,zero_add] at hh ⊢
          exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
      · simp only [spectralWindowPart,if_neg hj,mul_zero,zero_mul,norm_zero]
        positivity
    · simp only [spectralWindowPart,if_neg hi,zero_mul,norm_zero]
      positivity
  calc
    _ ≤ ∑ i, ∑ j, ((if i=j then e₁*‖f i‖*‖g i‖ else 0)+e₂*‖f i‖*‖g j‖) := by
      unfold weightedSpectralKernel
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hp i j)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc,
        Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      congr 1
      exact Finset.sum_comm

theorem spectralWindowPart_energy_le (s : Finset ι) (f : ι → ℂ) :
    (∑ i, ‖spectralWindowPart s f i‖^2)≤∑ i, ‖f i‖^2 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i∈s <;> simp [spectralWindowPart,hi,sq_nonneg]

/-- The complete inner/outer allocation: diagonal error times the scalar
energy, off-diagonal error times absolute denominator sums, and two global
Schur-test terms carrying an exterior energy. -/
theorem weightedSpectralKernel_centered_window_bound
    (c : ι → ι → ℂ) (c₀ : ℂ) (f g : ι → ℂ) (s : Finset ι)
    (C e₁ e₂ : ℝ) (hC : 0≤C) (he₁ : 0≤e₁) (he₂ : 0≤e₂)
    (hrow : ∀ i, ∑ j, ‖c i j‖≤C) (hcol : ∀ j, ∑ i, ‖c i j‖≤C)
    (hdiag : ∀ i∈s, ‖c i i-c₀‖≤e₁)
    (hoff : ∀ i∈s, ∀ j∈s, i≠j → ‖c i j‖≤e₂) :
    ‖weightedSpectralKernel c f g-c₀*∑ i, f i*g i‖≤
      e₁*Real.sqrt (∑ i, ‖f i‖^2)*Real.sqrt (∑ j, ‖g j‖^2)+
      e₂*(∑ i, ‖f i‖)*(∑ j, ‖g j‖)+
      (C+‖c₀‖)*(Real.sqrt (∑ i, ‖spectralWindowPart (Finset.univ\s) f i‖^2)*Real.sqrt (∑ j, ‖g j‖^2)+
        Real.sqrt (∑ i, ‖f i‖^2)*Real.sqrt (∑ j, ‖spectralWindowPart (Finset.univ\s) g j‖^2)) := by
  let e := centeredSpectralCoefficient c c₀
  have hCe : 0≤C+‖c₀‖ := add_nonneg hC (norm_nonneg _)
  have hr := centeredSpectralCoefficient_row_bound c c₀ C hrow
  have hc := centeredSpectralCoefficient_column_bound c c₀ C hcol
  have hin : ∀ i∈s, ∀ j∈s, ‖e i j‖ ≤ (if i=j then e₁ else e₂) := by
    intro i hi j hj
    by_cases hij : i=j
    · subst j
      simpa [e,centeredSpectralCoefficient] using hdiag i hi
    · simpa [e,centeredSpectralCoefficient,hij] using hoff i hi j hj hij
  have hinner := weightedSpectralKernel_inner_bound e f g s e₁ e₂ he₁ he₂ hin
  have hleft := weightedSpectralKernel_norm_le e (spectralWindowPart (Finset.univ\s) f) g
    (C+‖c₀‖) hCe hr hc
  have hright := weightedSpectralKernel_norm_le e (spectralWindowPart s f) (spectralWindowPart (Finset.univ\s) g)
    (C+‖c₀‖) hCe hr hc
  have hright' : ‖weightedSpectralKernel e (spectralWindowPart s f) (spectralWindowPart (Finset.univ\s) g)‖≤
      (C+‖c₀‖)*Real.sqrt (∑ i, ‖f i‖^2)*Real.sqrt (∑ j, ‖spectralWindowPart (Finset.univ\s) g j‖^2) :=
    hright.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (spectralWindowPart_energy_le s f)) hCe)
      (Real.sqrt_nonneg _))
  have hdiagSum := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  rw [← centeredSpectralKernel_eq,weightedSpectralKernel_window_split _ _ _ s]
  apply ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
  apply (add_le_add (add_le_add hinner hleft) hright').trans
  have he := mul_le_mul_of_nonneg_left hdiagSum he₁
  nlinarith

/-- The row budget gains a pointwise bound on the second denominator. -/
theorem weightedSpectralKernel_row_max_bound (c : ι → ι → ℂ) (f g : ι → ℂ)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hrow : ∀ i, ∑ j, ‖c i j‖≤C) (hg : ∀ j, ‖g j‖≤M) :
    ‖weightedSpectralKernel c f g‖≤C*M*∑ i, ‖f i‖ := by
  unfold weightedSpectralKernel
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, ‖f i‖*(M*∑ j, ‖c i j‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg j) (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)
    _ ≤ ∑ i, ‖f i‖*(M*C) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrow i) hM) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The column budget similarly gains a pointwise first-denominator bound. -/
theorem weightedSpectralKernel_column_max_bound (c : ι → ι → ℂ) (f g : ι → ℂ)
    (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hcol : ∀ j, ∑ i, ‖c i j‖≤C) (hf : ∀ i, ‖f i‖≤M) :
    ‖weightedSpectralKernel c f g‖≤C*M*∑ j, ‖g j‖ := by
  have he : weightedSpectralKernel c f g=weightedSpectralKernel (fun i j => c j i) g f := by
    unfold weightedSpectralKernel
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  exact weightedSpectralKernel_row_max_bound _ g f C M hC hM hcol hf

theorem spectralWindowPart_abs_sum_le (s : Finset ι) (f : ι → ℂ) :
    (∑ i, ‖spectralWindowPart s f i‖)≤∑ i, ‖f i‖ := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i∈s <;> simp [spectralWindowPart,hi]

/-- The precise max-tail allocation used in (4.45), (4.47) and (4.48).
The omitted outside diagonal main term is included in the centered row and
column budgets, rather than assumed to be small separately. -/
theorem weightedSpectralKernel_centered_window_max_bound
    (c : ι → ι → ℂ) (c₀ : ℂ) (f g : ι → ℂ) (s : Finset ι)
    (C e₁ e₂ Ftail Gtail : ℝ) (hC : 0≤C) (he₁ : 0≤e₁) (he₂ : 0≤e₂)
    (hF : 0≤Ftail) (hG : 0≤Gtail)
    (hrow : ∀ i, ∑ j, ‖c i j‖≤C) (hcol : ∀ j, ∑ i, ‖c i j‖≤C)
    (hdiag : ∀ i∈s, ‖c i i-c₀‖≤e₁)
    (hoff : ∀ i∈s, ∀ j∈s, i≠j → ‖c i j‖≤e₂)
    (hftail : ∀ i, i∉s → ‖f i‖≤Ftail) (hgtail : ∀ j, j∉s → ‖g j‖≤Gtail) :
    ‖weightedSpectralKernel c f g-c₀*∑ i, f i*g i‖≤
      e₁*(∑ i, ‖f i‖*‖g i‖)+e₂*(∑ i, ‖f i‖)*(∑ j, ‖g j‖)+
      (C+‖c₀‖)*(Ftail*(∑ j, ‖g j‖)+Gtail*(∑ i, ‖f i‖)) := by
  let e := centeredSpectralCoefficient c c₀
  have hCe : 0≤C+‖c₀‖ := add_nonneg hC (norm_nonneg _)
  have hr := centeredSpectralCoefficient_row_bound c c₀ C hrow
  have hc := centeredSpectralCoefficient_column_bound c c₀ C hcol
  have hin : ∀ i∈s, ∀ j∈s, ‖e i j‖ ≤ (if i=j then e₁ else e₂) := by
    intro i hi j hj
    by_cases hij : i=j
    · subst j
      simpa [e,centeredSpectralCoefficient] using hdiag i hi
    · simpa [e,centeredSpectralCoefficient,hij] using hoff i hi j hj hij
  have hinner := weightedSpectralKernel_inner_bound e f g s e₁ e₂ he₁ he₂ hin
  have hleft := weightedSpectralKernel_column_max_bound e (spectralWindowPart (Finset.univ\s) f) g
    (C+‖c₀‖) Ftail hCe hF hc (fun i => by
      by_cases hi : i∈s
      · simpa [spectralWindowPart,hi] using hF
      · simpa [spectralWindowPart,hi] using hftail i hi)
  have hright := weightedSpectralKernel_row_max_bound e (spectralWindowPart s f) (spectralWindowPart (Finset.univ\s) g)
    (C+‖c₀‖) Gtail hCe hG hr (fun j => by
      by_cases hj : j∈s
      · simpa [spectralWindowPart,hj] using hG
      · simpa [spectralWindowPart,hj] using hgtail j hj)
  have hright' := hright.trans (mul_le_mul_of_nonneg_left (spectralWindowPart_abs_sum_le s f) (mul_nonneg hCe hG))
  rw [← centeredSpectralKernel_eq,weightedSpectralKernel_window_split _ _ _ s]
  apply ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
  exact (add_le_add (add_le_add hinner hleft) hright').trans_eq (by ring)

end PolynomialWigner
