import PolynomialWigner.FreeStableAssociation
import Mathlib.Data.Fintype.Pigeonhole

/-! The initial infinite-family reduction in the free Bertini proof, with
literal factors, one fixed degree, nonzero levels, and proved stable-association
witnesses. No centralizer or finiteness conclusion is assumed here.

The arbitrary-degree theorem is now proved in `FreeBertiniTheorem`, using
`FreeCentralizerTheorem`, actual factor-intertwiner uniqueness, and
`FiniteFreeIntertwiners`. The latter uses finite word support, coefficient
germs and valuations, so the proof does not require the general stable-class
finiteness or universal free skew-field statements cited in the original
proof. `FreeQuadraticBertini` retains an independent elementary proof for
degree at most two. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

/-- Infinitely many reducible levels yield an infinite fixed-degree factor
family. Every swapped polynomial is actually stably associated to the original
one by the explicitly constructed two-by-two invertible matrices. -/
theorem infinite_reducible_levels_fixed_degree (p : NCPolynomial k) (hp : Nonconstant p)
    (hbad : {z : ℂ | ¬ Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}.Infinite) :
    ∃ n : ℕ, n < freeDegree p ∧ ∃ S : Set ℂ, S.Infinite ∧
      ∀ z ∈ S, z ≠ 0 ∧ ∃ a b : NCPolynomial k,
        p-algebraMap ℂ (NCPolynomial k) z=a*b ∧ Nonconstant a ∧ Nonconstant b ∧
        freeDegree a=n ∧ FreeStableAssociated p (b*a+algebraMap ℂ (NCPolynomial k) z) := by
  classical
  let T : Set ℂ := {z | z ≠ 0 ∧ ¬ Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}
  have hT : T.Infinite := by
    have he : T = {z : ℂ | ¬ Irreducible (p-algebraMap ℂ (NCPolynomial k) z)} \ {0} := by
      ext z
      simp [T,and_comm]
    rw [he]
    exact hbad.diff (Set.finite_singleton 0)
  letI : Infinite T := Set.infinite_coe_iff.mpr hT
  have hf (z : T) : ∃ a b : NCPolynomial k,
      p-algebraMap ℂ (NCPolynomial k) (z:ℂ)=a*b ∧ Nonconstant a ∧ Nonconstant b ∧
        freeDegree a < freeDegree p ∧ freeDegree b < freeDegree p := by
    have hh := exists_nonconstant_factors_of_not_irreducible
      (p-algebraMap ℂ (NCPolynomial k) (z:ℂ)) ((nonconstant_sub_scalar_iff p z).mpr hp) z.property.2
    simpa only [freeDegree_sub_scalar] using hh
  choose a b he ha hb hda hdb using hf
  let f : T → Fin (freeDegree p) := fun z => ⟨freeDegree (a z),hda z⟩
  obtain ⟨n,hn⟩ := Finite.exists_infinite_fiber f
  let F : Set T := f ⁻¹' {n}
  have hF : F.Infinite := Set.infinite_coe_iff.mp hn
  refine ⟨n,n.isLt,Subtype.val '' F,hF.image Subtype.val_injective.injOn,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨w.property.1,a w,b w,he w,ha w,hb w,?_,
    scalar_level_factor_stableAssociated p (a w) (b w) w w.property.1 (he w)⟩
  exact congrArg Fin.val hw

end PolynomialWigner
