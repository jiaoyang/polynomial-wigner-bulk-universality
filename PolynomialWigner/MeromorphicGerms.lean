import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The field of meromorphic germs

Germs are taken on a punctured neighborhood, so changing a value at the
center has no effect. The isolated-zero theorem supplies the field inverse.
This is the analytic coefficient field needed for Dyson algebraicity.
-/

noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner

abbrev PuncturedGerm (z : ℂ) := Filter.Germ (𝓝[≠] z) ℂ

def meromorphicGermSubring (z : ℂ) : Subring (PuncturedGerm z) where
  carrier := {g | ∃ f : ℂ → ℂ, MeromorphicAt f z ∧ (f : PuncturedGerm z) = g}
  zero_mem' := ⟨0, MeromorphicAt.const 0 z, rfl⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 z, rfl⟩
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro a ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

abbrev MeromorphicGerm (z : ℂ) := meromorphicGermSubring z

namespace MeromorphicGerm
variable {z : ℂ}

/-- Embed an actual meromorphic function into its punctured germ. -/
def ofFunction (f : ℂ → ℂ) (hf : MeromorphicAt f z) : MeromorphicGerm z :=
  ⟨(f : PuncturedGerm z), f, hf, rfl⟩

@[simp] theorem coe_ofFunction (f : ℂ → ℂ) (hf : MeromorphicAt f z) :
    (ofFunction f hf : PuncturedGerm z) = (f : PuncturedGerm z) := rfl

theorem ofFunction_eq_iff (f g : ℂ → ℂ) (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    ofFunction f hf = ofFunction g hg ↔ f =ᶠ[𝓝[≠] z] g := by
  rw [Subtype.ext_iff]
  exact Filter.Germ.coe_eq

instance : Nontrivial (MeromorphicGerm z) :=
  (meromorphicGermSubring z).nontrivial

instance : Inv (MeromorphicGerm z) where
  inv g := ⟨(g : PuncturedGerm z)⁻¹, by
    obtain ⟨f, hf, hfg⟩ := g.property
    exact ⟨f⁻¹, hf.inv, congrArg Inv.inv hfg⟩⟩

@[simp] theorem coe_inv (g : MeromorphicGerm z) :
    ((g⁻¹ : MeromorphicGerm z) : PuncturedGerm z) = (g : PuncturedGerm z)⁻¹ := rfl

theorem inv_zero : (0 : MeromorphicGerm z)⁻¹ = 0 := by
  apply Subtype.ext
  change (((0 : ℂ → ℂ)⁻¹ : ℂ → ℂ) : PuncturedGerm z) = (0 : PuncturedGerm z)
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun _ => (_root_.inv_zero : (0 : ℂ)⁻¹ = 0)

theorem mul_inv_cancel (g : MeromorphicGerm z) (hg : g ≠ 0) : g * g⁻¹ = 1 := by
  obtain ⟨f, hf, hfg⟩ := g.property
  have hne : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      apply hg
      apply Subtype.ext
      exact hfg.symm.trans (Filter.Germ.coe_eq.mpr hzero)
    · exact hne
  apply Subtype.ext
  change (g : PuncturedGerm z) * (g : PuncturedGerm z)⁻¹ = 1
  rw [← hfg]
  change ((f * f⁻¹ : ℂ → ℂ) : PuncturedGerm z) = ((1 : ℂ → ℂ) : PuncturedGerm z)
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hne] with w hw
  exact mul_inv_cancel₀ hw

instance : Field (MeromorphicGerm z) where
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- The constant germs give the complex coefficient-field embedding. -/
def constantHom (z : ℂ) : ℂ →+* MeromorphicGerm z where
  toFun c := ofFunction (fun _ => c) (MeromorphicAt.const c z)
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

instance : Algebra ℂ (MeromorphicGerm z) := (constantHom z).toAlgebra

@[simp] theorem coe_algebraMap (c : ℂ) :
    ((algebraMap ℂ (MeromorphicGerm z) c) : PuncturedGerm z) =
      (Filter.Germ.const c : PuncturedGerm z) := rfl

/-- The germ of the spectral coordinate. -/
def coordinate (z : ℂ) : MeromorphicGerm z :=
  ofFunction id (MeromorphicAt.id z)

@[simp] theorem ofFunction_add (f g : ℂ → ℂ)
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    ofFunction (f + g) (hf.add hg) = ofFunction f hf + ofFunction g hg := rfl

@[simp] theorem ofFunction_mul (f g : ℂ → ℂ)
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    ofFunction (f * g) (hf.mul hg) = ofFunction f hf * ofFunction g hg := rfl

@[simp] theorem ofFunction_neg (f : ℂ → ℂ) (hf : MeromorphicAt f z) :
    ofFunction (-f) hf.neg = -ofFunction f hf := rfl

@[simp] theorem ofFunction_inv (f : ℂ → ℂ) (hf : MeromorphicAt f z) :
    ofFunction f⁻¹ hf.inv = (ofFunction f hf)⁻¹ := rfl

end MeromorphicGerm
end PolynomialWigner
