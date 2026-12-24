import PolynomialWigner.MinimalMesoscopicOverlap

/-! The stochastic comparison step in Proposition 4.2. Local counts and
reciprocal sums enter as their original scalar budgets; the near-window
error is the actual simultaneous lifted-overlap maximum. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The exponent arithmetic for the comparison height in Proposition 4.2. -/
theorem microscopic_comparison_scale (n : ℝ) (hn : 0<n) :
    n^(-(2:ℝ)/3)*n^(-(1:ℝ)/6)=n^(-(5:ℝ)/6) := by
  rw [← Real.rpow_add hn]
  norm_num

/-- The pointwise comparison after normalizing the count and reciprocal
budgets by the physical matrix size. -/
theorem matrixSpectralRemainder_normalized_bound {N : ℕ}
    (x : Fin N → ℝ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (background U P : Matrix α α ℂ) (a₀ : α) (u : ℂ) (z w : ℂ)
    (E t a C Global Count Den : ℝ) (hN : 0<N) (ht : 0<t) (ha : 0≤a) (hC : 0≤C)
    (hz : ‖z-(E:ℂ)‖≤t/2) (hw : ‖w-(E:ℂ)‖≤t/2)
    (hzw : ‖z-w‖≤C*t*a)
    (hglobal : ∀ i, t< |x i-E| → ‖physicalSpectralWeight V i-(P a₀ a₀)⁻¹ • P‖≤ |Global|)
    (hcount : ∀ v, t≤v → particleCount x (E-v) (E+v)≤(N:ℝ)*|Count| *v)
    (hden : (∑ i, ‖((x i:ℂ)-z)⁻¹‖)+(∑ i, ‖((x i:ℂ)-w)⁻¹‖)≤(N:ℝ)*|Den|) :
    ‖matrixSpectralRemainder x (physicalSpectralWeight V) background U P (P a₀ a₀) u z‖ ≤
      ‖matrixSpectralRemainder x (physicalSpectralWeight V) background U P (P a₀ a₀) u w‖ +
      mesoscopicOverlapMaximum (fun i => x i-E) t V P a₀*|Den| +
      (16*C)*|Global| *|Count| *a := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hmax : 0≤mesoscopicOverlapMaximum (fun i => x i-E) t V P a₀ := NNReal.coe_nonneg _
  have hnear (i : Fin N) (hi : |x i-E| ≤t) :
      ‖physicalSpectralWeight V i-(P a₀ a₀)⁻¹ • P‖≤
        mesoscopicOverlapMaximum (fun i => x i-E) t V P a₀ := by
    simpa [physicalSpectralWeight_eq_overlap,physicalOverlap] using
      physicalOverlap_le_mesoscopicMaximum (fun i => x i-E) t V P a₀ i i hi hi
  have hh := matrixSpectralRemainder_bound x (physicalSpectralWeight V) background U P
    (P a₀ a₀) u z w E t (mesoscopicOverlapMaximum (fun i => x i-E) t V P a₀)
    |Global| ((N:ℝ)*|Count|) ((N:ℝ)*|Den|)
    ‖matrixSpectralRemainder x (physicalSpectralWeight V) background U P (P a₀ a₀) u w‖
    ht hmax (abs_nonneg _) (by positivity) hz hw hnear hglobal hden hcount le_rfl
  apply hh.trans
  have htail : ‖z-w‖/t≤C*a := (div_le_iff₀ ht).mpr (by nlinarith [hzw])
  calc
    _ ≤ ‖matrixSpectralRemainder x (physicalSpectralWeight V) background U P (P a₀ a₀) u w‖ +
        (N:ℝ)⁻¹ * (mesoscopicOverlapMaximum (fun i => x i-E) t V P a₀*((N:ℝ)*|Den|) +
          |Global| *(16*((N:ℝ)*|Count|)*(C*a))) := by
      gcongr
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by field_simp [ne_of_gt hn]; ring

/-- Proposition 4.2's stochastic comparison. The original count and
reciprocal-sum events, the reference averaged law, and Lemma 4.1 together
imply the full matrix remainder estimate. The event can cover a whole
compact parameter set, so this theorem does not require a label union. -/
theorem matrixSpectralRemainder_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ)
    (V : (N : ℕ) → Ω → Matrix (α × Fin N) (Fin N) ℂ)
    (background : ℕ → Ω → Matrix α α ℂ) (U P : Matrix α α ℂ) (a₀ : α) (u : ℂ)
    (E : ℝ) (z w : ℕ → ℂ) (C : ℝ) (hC : 0≤C)
    (Global Count Den : ℕ → Ω → ℝ) (G : ℕ → Set Ω)
    (hG : ∀ D : ℝ, 0<D → ∀ᶠ N in atTop, μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hgeometry : ∀ᶠ N in atTop,
      ‖z N-(E:ℂ)‖≤(N:ℝ)^(-(2:ℝ)/3)/2 ∧
      ‖w N-(E:ℂ)‖≤(N:ℝ)^(-(2:ℝ)/3)/2 ∧
      ‖z N-w N‖≤C*(N:ℝ)^(-(5:ℝ)/6))
    (hglobal : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ i, (N:ℝ)^(-(2:ℝ)/3)< |x N ω i-E| →
      ‖physicalSpectralWeight (V N ω) i-(P a₀ a₀)⁻¹ • P‖≤ |Global N ω|)
    (hcount : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ v, (N:ℝ)^(-(2:ℝ)/3)≤v →
      particleCount (x N ω) (E-v) (E+v)≤(N:ℝ)*|Count N ω| *v)
    (hden : ∀ᶠ N in atTop, ∀ ω∈G N,
      (∑ i, ‖((x N ω i:ℂ)-z N)⁻¹‖)+(∑ i, ‖((x N ω i:ℂ)-w N)⁻¹‖)≤(N:ℝ)*|Den N ω|)
    (hGlobal : StochasticallyDominated μ Global (fun _ => 1))
    (hCount : StochasticallyDominated μ Count (fun _ => 1))
    (hDen : StochasticallyDominated μ Den (fun _ => 1))
    (hnear : StochasticallyDominated μ
      (fun N ω => mesoscopicOverlapMaximum (fun i => x N ω i-E) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)))
    (href : StochasticallyDominated μ
      (fun N ω => ‖matrixSpectralRemainder (x N ω) (physicalSpectralWeight (V N ω))
        (background N ω) U P (P a₀ a₀) u (w N)‖) (fun N => (N:ℝ)^(-(1:ℝ)/6))) :
    StochasticallyDominated μ
      (fun N ω => ‖matrixSpectralRemainder (x N ω) (physicalSpectralWeight (V N ω))
        (background N ω) U P (P a₀ a₀) u (z N)‖) (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  have hn : StochasticallyDominated μ
      (fun N ω => mesoscopicOverlapMaximum (fun i => x N ω i-E) ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀*|Den N ω|)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
    simpa only [mul_one] using hnear.mul hDen.abs
  have ha : ∀ᶠ N : ℕ in atTop, 0<(N:ℝ)^(-(1:ℝ)/6) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hdet := stochasticallyDominated_of_bound (μ:=μ)
    (fun N _ => (N:ℝ)^(-(1:ℝ)/6)) (fun N => (N:ℝ)^(-(1:ℝ)/6)) ha
    (ha.mono fun N hN _ => le_of_eq (abs_of_pos hN))
  have hf : StochasticallyDominated μ
      (fun N ω => (16*C)*|Global N ω| *|Count N ω| *(N:ℝ)^(-(1:ℝ)/6))
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
    have hh := ((hGlobal.abs.mul hCount.abs).const_mul (16*C)).mul hdet
    simpa only [mul_one,one_mul,mul_assoc] using hh
  apply ((href.add_same_scale hn).add_same_scale hf).mono_on_good_event G hG _
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hgeometry,hglobal,hcount,hden,eventually_ge_atTop 1] with N hgeo hglob hcnt hdn hN
  intro ω hω
  rw [abs_of_nonneg (norm_nonneg _)]
  apply le_trans _ (le_abs_self _)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  apply matrixSpectralRemainder_normalized_bound (x N ω) (V N ω) (background N ω) U P a₀ u
    (z N) (w N) E ((N:ℝ)^(-(2:ℝ)/3)) ((N:ℝ)^(-(1:ℝ)/6)) C
    (Global N ω) (Count N ω) (Den N ω) (by omega) (Real.rpow_pos_of_pos hn _)
    (Real.rpow_nonneg hn.le _) hC hgeo.1 hgeo.2.1 _ (hglob ω hω) (hcnt ω hω) (hdn ω hω)
  simpa only [mul_assoc,microscopic_comparison_scale (N:ℝ) hn] using hgeo.2.2

end PolynomialWigner
