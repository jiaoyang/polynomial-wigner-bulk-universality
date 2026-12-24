import PolynomialWigner.NonregularResolventCoordinate
import PolynomialWigner.BoundaryStability
import PolynomialWigner_Paper.WardOrder

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {k d N : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000

def AffineIdentities (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Prop :=
  let G := (P.evaluate z X)⁻¹
  let J := fullPhysicalLift (n:=Fin N) (distinguished d)
  hermitianImag G = (z.im : ℂ) • (G*J*Gᴴ) ∧
  hermitianImag G = (z.im : ℂ) • (Gᴴ*J*G) ∧
  (∀ w : ℂ, w.im ≠ 0 → G - (P.evaluate w X)⁻¹ = (z-w) • (G*J*(P.evaluate w X)⁻¹)) ∧
  HasDerivAt (fun w => (P.evaluate w X)⁻¹) (G*J*G) z

theorem affineIdentities (P : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r)ᴴ=X r) (hd : ∀ w : ℂ, w.im ≠ 0 → (P.evaluate w X).det ≠ 0)
    (z : ℂ) (hz : z.im ≠ 0) : AffineIdentities P X z := by
  let H := P.evaluate 0 X
  let J := fullPhysicalLift (n:=Fin N) (distinguished d)
  have hh : Hᴴ=H := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have hK : ∀ r, star (P.K r b a) = P.K r a b := fun r =>
      congrArg (fun A => A a b) (P.hermitian r)
    have hK₀ : star (P.K₀ b a) = P.K₀ a b := congrArg (fun A => A a b) P.hermitian₀
    have hx : ∀ r, star (X r j i) = X r i j := fun r => congrArg (fun A => A i j) (hX r)
    simp [H,conjTranspose_apply,Pencil.evaluate,Pencil.constant,star_sum,hK,hK₀,hx,
      eq_comm, mul_comm]
    split
    · exact hK₀.symm
    · exact (map_zero _).symm
  have hj : Jᴴ=J := by
    unfold J
    rw [fullPhysicalLift_conjTranspose, distinguished_hermitian.eq]
  have he : ∀ w, P.evaluate w X=H-w • J := P.evaluate_spectral_affine X
  have hu : ∀ w : ℂ, w.im ≠ 0 → (H-w • J).det ≠ 0 := fun w hw => by
    rw [← he]; exact hd w hw
  unfold AffineIdentities
  dsimp only
  simp only [he]
  obtain ⟨ha,hb⟩ := hermitian_pencil_ward H J z hh hj (hu z hz)
  refine ⟨ha,hb,?_, matrix_pencil_inverse_hasDerivAt H J z (hu z hz)⟩
  intro w hw
  exact pencil_resolvent_identity H J _ _ z w
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hu z hz)))
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hu w hw)))

end PolynomialWigner.Paper45
