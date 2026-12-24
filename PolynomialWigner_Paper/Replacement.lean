import PolynomialWigner.ActualZeroEntryEvent
import PolynomialWigner_Paper.Ward

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {k d N : ℕ}
set_option maxHeartbeats 400000

def frozen (a : EntryIndex k N) (y : OtherEntry a → ℂ) (x : ℂ) :=
  hermitianMatricesFromEntries (replaceEntry a x y)

theorem unitBound (i j : Fin N) (x : ℂ) :
    ‖(stdBasisMatrix i j x : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ‖x‖ := by
  apply (euclidean_le_hs _).trans
  apply Real.sqrt_le_iff.mpr
  simp [entryEnergy,stdBasisMatrix,ite_and,apply_ite,ite_pow]

theorem oneInput (a : EntryIndex k N) (s : Fin k) (x : ℂ) :
    ‖hermitianMatricesFromEntries (Pi.single a x) s‖ ≤ 2*‖x‖ := by
  have he : hermitianEntryProjection (Pi.single a x) =
      Pi.single a (if a.2.1.1 = a.2.1.2 then (x.re : ℂ) else x) := by
    funext b
    by_cases h : b=a <;> simp [hermitianEntryProjection,Pi.single_apply,h]
  unfold hermitianMatricesFromEntries
  rw [he]
  rcases a with ⟨r,⟨⟨i,j⟩,h⟩⟩
  change i ≤ j at h
  rcases h.eq_or_lt with rfl|h
  · simp only [if_true,matricesFromEntries_single_diagonal]
    split
    · apply (unitBound _ _ _).trans
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith [Complex.abs_re_le_norm x, norm_nonneg x]
    · simp
  · simp only [if_neg h.ne,matricesFromEntries_single_offdiagonal r i j h]
    split
    · exact (norm_add_le _ _).trans ((add_le_add (unitBound _ _ _) (unitBound _ _ _)).trans_eq
        (by rw [norm_star,two_mul]))
    · simp

theorem frozenNorm (a : EntryIndex k N) (y : OtherEntry a → ℂ) (x w : ℂ) (s : Fin k) :
    ‖frozen a y w s‖ ≤ ‖frozen a y x s‖ + 2*‖w-x‖ := by
  have he : replaceEntry a w y = replaceEntry a x y + Pi.single a (w-x) := by
    funext b
    by_cases h : b = a <;> simp [h,replaceEntry,Pi.single_apply]
  unfold frozen
  rw [he,hermitianMatricesFromEntries_add,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (oneInput _ _ _))

theorem evalShift (P : Pencil k d) (a : EntryIndex k N) (y : OtherEntry a → ℂ)
    (z x w : ℂ) :
    P.evaluate z (frozen a y w) = P.evaluate z (frozen a y x) - P.hermitianEntryPerturbation a (w-x) := by
  unfold frozen
  rw [P.evaluate_hermitianReplaceEntry z a w,P.evaluate_hermitianReplaceEntry z a x]
  simp only [Pencil.hermitianEntryPerturbation,Pencil.actualHermitianDirections,
    Bool.false_eq_true,if_false,if_true,Complex.sub_re,Complex.sub_im,sub_smul]
  abel

def supportSize (d : ℕ) := ((2*(d+1):ℕ):ℝ)
def changeCost (d : ℕ) (C K : ℝ) := blockConstant d * (2*(supportSize d)^3*C^2*(4*K*3))

theorem replacementDifference (P : Pencil k d) {p : NCPolynomial k} (hp : P.Realizes p)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (z x w : ℂ) (hz : z.im ≠ 0)
    {C K t : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (ht : 0 ≤ t)
    (hK : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hG : ∀ i j, ‖P.physicalResolvent z (frozen a y x) i j‖ ≤ C)
    (hs : (supportSize d)^2*C*(4*K*(3*t)) ≤ 1/2)
    (hx : ‖x‖ ≤ t) (hw : ‖w‖ ≤ 2*t) (i j : Fin N) :
    ‖P.physicalResolvent z (frozen a y w) i j - P.physicalResolvent z (frozen a y x) i j‖ ≤
      changeCost d C K * t := by
  letI : Nonempty (Fin N) := ⟨i⟩
  let L := P.evaluate z (frozen a y x)
  let H := P.evaluate z (frozen a y w)
  let V := P.hermitianEntryPerturbation a (w-x)
  let S := actualEntrySupport (d:=d) a
  have he : H = L - V := evalShift P a y z x w
  have hcard : (S.card:ℝ) ≤ supportSize d := by
    unfold S supportSize
    exact_mod_cast actualEntrySupport_card_le (d:=d) a
  have hg : ∀ a b, ‖L⁻¹ a b‖ ≤ C := by
    rintro ⟨c,u⟩ ⟨b,v⟩
    exact (entry_op (P.physicalResolvent z (frozen a y x) u v) c b).trans (hG u v)
  have hv : ∀ a b, ‖V a b‖ ≤ 4*K*(3*t) := by
    intro u v
    apply (P.hermitianEntryPerturbation_entry_le a (w-x) K hk hK u v).trans
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity)
  have h1 := P.evaluate_hermitianReplaceEntry_isUnit p hp z hz a x y
  have h2 := P.evaluate_hermitianReplaceEntry_isUnit p hp z hz a w y
  have hi : L⁻¹ * L = 1 := by rw [nonsing_inv_eq_ringInverse]; exact Ring.inverse_mul_cancel _ h1
  have hj : (L-V)*H⁻¹ = 1 := by rw [←he,nonsing_inv_eq_ringInverse]; exact Ring.mul_inverse_cancel _ h2
  have hs' : (S.card:ℝ)^2*C*(4*K*(3*t)) ≤ 1/2 := by apply le_trans _ hs; gcongr
  have hd := supported_inverse_entry_difference_le S L L⁻¹ V H⁻¹ C (4*K*(3*t))
    hc (by positivity) hi hj (P.hermitianEntryPerturbation_mul_projection a _)
    (P.projection_mul_hermitianEntryPerturbation a _) hg hv hs'
  apply (opNorm_le (P.physicalResolvent z (frozen a y w) i j - P.physicalResolvent z (frozen a y x) i j)).trans
  rw [changeCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ blockConstant_nonneg
  apply maxEntry_le_of_bound
  · have : 0 ≤ supportSize d := (Nat.cast_nonneg _).trans hcard
    positivity
  intro u v
  apply (hd (u,i) (v,j)).trans
  rw [show 2*supportSize d^3*C^2*(4*K*3)*t = 2*supportSize d^3*C^2*(4*K*(3*t)) by ring]
  gcongr

#print axioms replacementDifference
end PolynomialWigner.Paper45
