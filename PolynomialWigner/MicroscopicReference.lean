import PolynomialWigner.RegularBoundaryTraceBounds
import PolynomialWigner.PhysicalSpectralMean
import PolynomialWigner.StochasticClosure

/-! The reference-point remainder in Proposition 4.2 follows from the
ordinary averaged local law and the proved analytic Dyson boundary germ. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The full physical Dyson matrix has a linear boundary error. -/
theorem regular_boundary_matrix_linear_bound {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (hHol : UpperHolomorphic D) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ z : ℂ, ‖z-(E:ℂ)‖<δ → 0<z.im →
      ‖D.M z-b.plus‖≤C*‖z-(E:ℂ)‖ := by
  obtain ⟨⟨Fp,Fm,hp,hm,hpE,hmE,hpa,hma⟩,_,_⟩ :=
    boundary_analyticity_and_density_direction D E b hR.1 hHol hR.2.2
  obtain ⟨C,hC,hbound⟩ := hp.differentiableAt.isBigO_sub.exists_pos
  have hevent : ∀ᶠ z : ℂ in 𝓝 (E:ℂ), 0<z.im → ‖D.M z-b.plus‖≤C*‖z-(E:ℂ)‖ := by
    filter_upwards [hbound.bound,hpa] with z hz he hzi
    rw [he hzi,← hpE]
    exact hz
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hevent
  exact ⟨δ,C,hδ,hC,fun z hz => hball (by simpa only [Metric.mem_ball,dist_eq_norm] using hz)⟩

/-- The comparison point used in the paper has a deterministic error much
smaller than the final microscopic remainder scale. -/
theorem regular_boundary_matrix_comparison_point {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (hHol : UpperHolomorphic D) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ‖D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)-b.plus‖≤C*(N:ℝ)^(-(5:ℝ)/6) := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := regular_boundary_matrix_linear_bound D E b hR hHol
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(-(5:ℝ)/6)) atTop (𝓝 0) := by
    simpa only [neg_div] using (tendsto_rpow_neg_atTop (show 0<(5:ℝ)/6 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_lt_const hδ,eventually_ge_atTop 1] with N hδN hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hη : 0<(N:ℝ)^(-(5:ℝ)/6) := Real.rpow_pos_of_pos hn _
  have hnorm : ‖((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)-(E:ℂ)‖=(N:ℝ)^(-(5:ℝ)/6) := by
    simp [norm_mul,abs_of_pos hη]
  have hh := hbound ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)
    (by rw [hnorm]; exact hδN) (by simpa using hη)
  exact hh.trans_eq (congrArg (fun t : ℝ => C*t) hnorm)

/-- In particular the deterministic boundary error obeys the microscopic
N^(-1/6) stochastic scale under any probability law. -/
theorem regular_boundary_matrix_comparison_stochastic
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k d : ℕ} {L : Pencil k d} (D : DysonData L) (E : ℝ) (b : BoundaryData d)
    (hR : RegularAt D E b) (hHol : UpperHolomorphic D) :
    StochasticallyDominated μ
      (fun N _ => ‖D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)-b.plus‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  obtain ⟨C,hC,hbound⟩ := regular_boundary_matrix_comparison_point D E b hR hHol
  apply StochasticallyDominated.remove_constant_scale hC
  apply stochasticallyDominated_of_bound
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _)
  · filter_upwards [hbound,eventually_ge_atTop 1] with N hboundN hN
    intro ω
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hboundN.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)) hC.le)

variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}

/-- The distinguished entry of the actual spectral mean is the ordinary
Stieltjes transform whenever the Schur lift is physically normalized. -/
theorem matrixSpectralTransform_first_entry (x : Fin N → ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (background : Matrix α α ℂ) (a₀ : α)
    (hbackground : background a₀ a₀=0)
    (hphysical : ∀ i, physicalSpectralWeight V i a₀ a₀=1) (z : ℂ) :
    matrixSpectralTransform x (physicalSpectralWeight V) background z a₀ a₀ =
      physicalStieltjes x z := by
  simp [matrixSpectralTransform,physicalStieltjes,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sum_apply,hbackground,hphysical,smul_eq_mul]

/-- Removing the scalar density mode is a fixed bounded linear operation
on the error from the upper boundary matrix. -/
theorem norm_density_centering_le (A U P : Matrix α α ℂ) (a₀ : α) (hP : P a₀ a₀≠0) :
    ‖A-U-((A a₀ a₀-U a₀ a₀)/P a₀ a₀) • P‖ ≤
      (1+‖P‖/‖P a₀ a₀‖)*‖A-(U+Complex.I • P)‖ := by
  let T := A-(U+Complex.I • P)
  have heq : A-U-((A a₀ a₀-U a₀ a₀)/P a₀ a₀) • P = T-(T a₀ a₀/P a₀ a₀) • P := by
    ext i j
    simp only [T,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ ‖T‖+‖(T a₀ a₀/P a₀ a₀) • P‖ := norm_sub_le _ _
    _ = ‖T‖+‖T a₀ a₀‖/‖P a₀ a₀‖*‖P‖ := by rw [norm_smul,norm_div]
    _ ≤ ‖T‖+‖T‖/‖P a₀ a₀‖*‖P‖ := by
      gcongr
      exact Matrix.norm_entry_le_entrywise_sup_norm T
    _ = _ := by ring

/-- The reference spectral remainder is bounded directly by the ordinary
averaged-matrix error from the physical boundary value. -/
theorem matrixSpectralRemainder_reference_bound (x : Fin N → ℝ)
    (V : Matrix (α × Fin N) (Fin N) ℂ) (background U P : Matrix α α ℂ) (a₀ : α)
    (hbackground : background a₀ a₀=0) (hphysical : ∀ i, physicalSpectralWeight V i a₀ a₀=1)
    (hP : P a₀ a₀≠0) (z : ℂ) :
    ‖matrixSpectralRemainder x (physicalSpectralWeight V) background U P (P a₀ a₀) (U a₀ a₀) z‖ ≤
      (1+‖P‖/‖P a₀ a₀‖)*‖matrixSpectralTransform x (physicalSpectralWeight V) background z-(U+Complex.I • P)‖ := by
  unfold matrixSpectralRemainder
  rw [← matrixSpectralTransform_first_entry x V background a₀ hbackground hphysical z]
  exact norm_density_centering_le _ U P a₀ hP

/-- The ordinary averaged local law at the comparison point supplies the
reference remainder used in the microscopic spectral comparison. -/
theorem matrixSpectralRemainder_reference_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k d : ℕ} {L : Pencil k d} (D : DysonData L) (E : ℝ) (b : BoundaryData d)
    (hR : RegularAt D E b) (hHol : UpperHolomorphic D)
    (x : (N : ℕ) → Ω → Fin N → ℝ)
    (V : (N : ℕ) → Ω → Matrix (Fin (d+1) × Fin N) (Fin N) ℂ)
    (background : ℕ → Ω → InternalMatrix d)
    (hbackground : ∀ᶠ N in atTop, ∀ ω, background N ω 0 0=0)
    (hphysical : ∀ᶠ N in atTop, ∀ ω i, physicalSpectralWeight (V N ω) i 0 0=1)
    (hlocal : StochasticallyDominated μ
      (fun N ω => ‖matrixSpectralTransform (x N ω) (physicalSpectralWeight (V N ω))
        (background N ω) ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) -
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6))) :
    StochasticallyDominated μ
      (fun N ω => ‖matrixSpectralRemainder (x N ω) (physicalSpectralWeight (V N ω))
        (background N ω) b.U b.P (b.P 0 0) (b.U 0 0)
        ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  have hb := regular_boundary_matrix_comparison_stochastic μ D E b hR hHol
  have hboundary : StochasticallyDominated μ
      (fun N ω => ‖matrixSpectralTransform (x N ω) (physicalSpectralWeight (V N ω))
        (background N ω) ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)-b.plus‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
    apply (hlocal.add_same_scale hb).mono _ (Eventually.of_forall fun _ => le_rfl)
    exact Eventually.of_forall fun N ω => by
      rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  let C := 1+‖b.P‖/‖b.P 0 0‖
  have hC : 0≤C := by dsimp [C]; positivity
  have hP : b.P 0 0≠0 := by
    intro hz
    have hh := b.sigma_pos
    rw [hz] at hh
    norm_num at hh
  apply (hboundary.const_mul C).mono _ (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hbackground,hphysical] with N hbg hphys
  intro ω
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  exact matrixSpectralRemainder_reference_bound (x N ω) (V N ω) (background N ω)
    b.U b.P 0 (hbg ω) (hphys ω) hP _

end PolynomialWigner
