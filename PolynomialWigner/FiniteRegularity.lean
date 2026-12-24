import PolynomialWigner.DysonClosedStrip
import PolynomialWigner.StabilityInfinity

/-!
# Finite exceptional set for regularity

The deterministic argument of Proposition 2.5 is assembled here: nilpotency
of the actual auxiliary limiting tuple yields stability at infinity and one
stable upper point; the Dyson equation gives algebraicity; algebraic branches
continue outside finitely many real energies; stability remains nonzero off
a further finite set; compactness and the limit at infinity give all-height
bounds. Holomorphy and the physical auxiliary limit are explicit inputs.
-/

noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {L : Pencil k d}

/-- An injective nilpotent auxiliary limit supplies an actual stable point in
the upper half-plane; no separate stable-point assumption is required. -/
theorem exists_upper_stable_point_of_nilpotent_limit (D : DysonData L)
    (Mlimit : InternalMatrix d)
    (hlim : Tendsto D.M (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 Mlimit))
    (hHerm : Mlimit.conjTranspose = Mlimit) (ν : ℕ)
    (hNil : JointlyNilpotentAt (fun r => Mlimit * L.K r) ν) :
    ∃ z : ℂ, 0 < z.im ∧ Function.Injective (L.stability (D.M z) (D.M z)) := by
  obtain ⟨C, _, hStable⟩ := stability_bounds_of_nilpotent_limit L D.M Mlimit hlim hHerm ν hNil
  rw [eventually_inf_principal] at hStable
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp hStable
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (id : ℂ → ℂ) K)
  let z : ℂ := ((|B| + 1 : ℝ) : ℂ) * Complex.I
  have hPos : 0 < z.im := by simp [z]; positivity
  have hNorm : ‖z‖ = |B| + 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < |B| + 1)]
  have hzK : z ∉ K := by
    intro hz
    have h := hB z hz
    change ‖z‖ ≤ B at h
    rw [hNorm] at h
    linarith [le_abs_self B]
  obtain ⟨Q, hleft, _, _⟩ := hout hzK hPos
  exact ⟨z, hPos, Function.LeftInverse.injective hleft⟩

/-- Proposition 2.5's deterministic finite-exception regularity conclusion,
from the physical holomorphic branch and its Hermitian jointly nilpotent
auxiliary limit. Polynomial relations, analytic continuation, bounded
stability inverses, and the finite exceptional set are all proved here. -/
theorem conditionR_outside_finite_set_of_nilpotent_limit (D : DysonData L)
    (hHol : UpperHolomorphic D) (Mlimit : InternalMatrix d)
    (hlim : Tendsto D.M (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 Mlimit))
    (hHerm : Mlimit.conjTranspose = Mlimit) (ν : ℕ)
    (hNil : JointlyNilpotentAt (fun r => Mlimit * L.K r) ν) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional, ConditionR D E := by
  obtain ⟨z, hz, hStable⟩ :=
    exists_upper_stable_point_of_nilpotent_limit D Mlimit hlim hHerm ν hNil
  obtain ⟨exceptional, hFin, hPatch⟩ :=
    upper_dyson_finite_closed_strip_exceptional_set D hHol z hz hStable
  refine ⟨exceptional, hFin, fun E hE => ?_⟩
  obtain ⟨δ, hδ, M, hM, heq, hdet⟩ := hPatch E hE
  have hlimM := tendsto_closed_strip_patch E δ M D.M Mlimit (fun w _ hw => heq w hw) hlim
  exact conditionR_of_closed_strip_and_nilpotent_limit D E δ hδ M hM
    (fun w _ hw => heq w hw) hdet Mlimit hlimM hHerm ν hNil

end PolynomialWigner
