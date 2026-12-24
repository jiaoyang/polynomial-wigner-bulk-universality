import PolynomialWigner.MicroscopicHeightDescent
import PolynomialWigner.SchurPairEnergy
import PolynomialWigner.Stochastic

/-! Microscopic entry control from the original mesoscopic comparison bounds.
The comparison exponent may be chosen arbitrarily small before N. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Norm
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem hermitian_schur_height_norm_bound
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (E : ℝ)
    {η t : ℝ} (hη : 0<η) (hηt : η≤t)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D) :
    ‖schurHermitianResolvent D V H E η‖≤
      (t/η)*‖schurHermitianResolvent D V H E t‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (div_nonneg (hη.trans_le hηt).le hη.le)
    (norm_nonneg _))).mpr
  intro i j
  exact hermitian_schur_height_entry_bound H hH E hη hηt D V hD
    (fun a b => Matrix.norm_entry_le_entrywise_sup_norm _) i j

theorem schurHermitianResolvent_norm_negative
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (D : Matrix m m ℂ)
    (V : Matrix m n ℂ) (hD : D.conjTranspose=D) (E η : ℝ) :
    ‖schurHermitianResolvent D V H E (-η)‖=‖schurHermitianResolvent D V H E η‖ := by
  rw [←schurHermitianResolvent_adjoint D V H hH E η hD,Matrix.norm_conjTranspose]

end Norm

/-- Arbitrarily small mesoscopic losses yield stochastic entry bounds at the
microscopic height itself. The input controls genuine resolvents at the raised
height η_N N^δ; no estimate at the microscopic height is assumed. -/
theorem microscopic_schur_entries_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m n : ℕ → Type*) [∀ N, Fintype (m N)] [∀ N, Fintype (n N)] [∀ N, DecidableEq (n N)]
    (D : (N : ℕ) → Ω → Matrix (m N) (m N) ℂ)
    (V : (N : ℕ) → Ω → Matrix (m N) (n N) ℂ)
    (H : (N : ℕ) → Ω → Matrix (n N) (n N) ℂ)
    (hH : ∀ N ω, (H N ω).IsHermitian) (hD : ∀ N ω, (D N ω).conjTranspose=D N ω)
    (E η : ℕ → ℝ) (hη : ∀ᶠ N in atTop, 0<η N)
    (hmeso : ∀ δ : ℝ, 0<δ → StochasticallyDominated μ
      (fun N ω => ‖schurHermitianResolvent (D N ω) (V N ω) (H N ω) (E N)
        (η N*(N:ℝ)^δ)‖) (fun _ => 1)) :
    StochasticallyDominated μ
      (fun N ω => ‖schurHermitianResolvent (D N ω) (V N ω) (H N ω) (E N) (η N)‖)
      (fun _ => 1) := by
  refine ⟨Filter.Eventually.of_forall (fun _ => zero_lt_one),?_⟩
  intro ε B hε hB
  have hδ : 0<ε/2 := by positivity
  filter_upwards [(hmeso (ε/2) hδ).2 (ε/2) B hδ hB,hη,eventually_ge_atTop 1]
    with N hprob hηN hN
  apply (measure_mono ?_).trans hprob
  intro ω hω
  simp only [Set.mem_setOf_eq,abs_norm,mul_one] at hω ⊢
  by_contra hn
  have hbound := le_of_not_gt hn
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hp : 1≤(N:ℝ)^(ε/2) := Real.one_le_rpow hN1 hδ.le
  have hηt : η N≤η N*(N:ℝ)^(ε/2) := by nlinarith
  have hd := hermitian_schur_height_norm_bound (H N ω) (hH N ω) (E N) hηN hηt
    (D N ω) (V N ω) (hD N ω)
  have hr : η N*(N:ℝ)^(ε/2)/η N=(N:ℝ)^(ε/2) := by field_simp
  rw [hr] at hd
  have hlim := hd.trans (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hNp.le _))
  rw [←Real.rpow_add hNp,show ε/2+ε/2=ε by ring] at hlim
  exact (not_lt_of_ge hlim) hω

/-- Both microscopic signs have the same entry bound by the actual adjoint
identity; there is no separate lower-half-plane local-law assumption. -/
theorem microscopic_schur_entries_both_signs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m n : ℕ → Type*) [∀ N, Fintype (m N)] [∀ N, Fintype (n N)] [∀ N, DecidableEq (n N)]
    (D : (N : ℕ) → Ω → Matrix (m N) (m N) ℂ)
    (V : (N : ℕ) → Ω → Matrix (m N) (n N) ℂ)
    (H : (N : ℕ) → Ω → Matrix (n N) (n N) ℂ)
    (hH : ∀ N ω, (H N ω).IsHermitian) (hD : ∀ N ω, (D N ω).conjTranspose=D N ω)
    (E η : ℕ → ℝ) (hη : ∀ᶠ N in atTop, 0<η N)
    (hmeso : ∀ δ : ℝ, 0<δ → StochasticallyDominated μ
      (fun N ω => ‖schurHermitianResolvent (D N ω) (V N ω) (H N ω) (E N)
        (η N*(N:ℝ)^δ)‖) (fun _ => 1)) (sign : ℕ → Bool) :
    StochasticallyDominated μ
      (fun N ω => ‖schurHermitianResolvent (D N ω) (V N ω) (H N ω) (E N)
        (if sign N then η N else -η N)‖) (fun _ => 1) := by
  have hh := microscopic_schur_entries_stochasticallyDominated μ m n D V H hH hD E η hη hmeso
  have he (N : ℕ) (ω : Ω) :
      ‖schurHermitianResolvent (D N ω) (V N ω) (H N ω) (E N)
        (if sign N then η N else -η N)‖=
      ‖schurHermitianResolvent (D N ω) (V N ω) (H N ω) (E N) (η N)‖ := by
    cases sign N
    · simpa using schurHermitianResolvent_norm_negative (H N ω) (hH N ω)
        (D N ω) (V N ω) (hD N ω) (E N) (η N)
    · rfl
  simpa only [he] using hh

end PolynomialWigner
