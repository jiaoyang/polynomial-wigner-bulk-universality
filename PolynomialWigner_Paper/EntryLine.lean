import PolynomialWigner_Paper.MicroEvent
import PolynomialWigner.ActualJetMajorants

noncomputable section
open Matrix MeasureTheory Filter
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {k N d : ℕ} {P : Pencil k d}
set_option maxHeartbeats 1000000

abbrev Ix (d N : ℕ) := Fin (d+1) × Fin N

def entryLine (v : Coord k N) (x : Config k N) (t : ℝ) :=
  replaceEntry v.1 (if v.2 then ⟨(x v.1).re,(x v.1).im+t⟩ else
    ⟨(x v.1).re+t,(x v.1).im⟩) (fun j => x j)

@[simp] theorem entryZero (v : Coord k N) (x : Config k N) : entryLine v x 0 = x := by
  simp only [entryLine,add_zero,Complex.eta,ite_self]
  exact replaceEntry_original (fun j z => z j) v.1 x

def entryPartial (v : Coord k N) (f : Config k N → ℂ) (x : Config k N) :=
  deriv (fun t => f (entryLine v x t)) 0

def partials : List (Coord k N) → (Config k N → ℂ) → Config k N → ℂ
  | [],f => f
  | v::l,f => entryPartial v (partials l f)

def atomG (P : Pencil k d) (z : ℂ) (x : Config k N) :=
  (P.evaluate z (hermitianMatricesFromEntries x))⁻¹

def entryAtom (P : Pencil k d) (z : ℂ) (i j : Ix d N) (x : Config k N) := atomG P z x i j

theorem lineEval (P : Pencil k d) (z : ℂ) (v : Coord k N) (x : Config k N) (t : ℝ) :
    P.evaluate z (hermitianMatricesFromEntries (entryLine v x t)) =
    P.evaluate z (hermitianMatricesFromEntries x) - t • P.actualHermitianDirections v.1 v.2 := by
  conv_rhs => lhs; rw [← entryZero v x]
  unfold entryLine
  split_ifs with h
  · conv_rhs => lhs; rw [P.evaluate_hermitianReplaceEntry]
    rw [P.evaluate_hermitianReplaceEntry]
    simp only [Pencil.actualHermitianDirections,h,if_true,add_zero,add_smul]
    abel
  · conv_rhs => lhs; rw [P.evaluate_hermitianReplaceEntry]
    rw [P.evaluate_hermitianReplaceEntry]
    simp only [Pencil.actualHermitianDirections,h,if_neg h,add_zero,add_smul]
    abel_nf
    conv_lhs => rhs; rhs; rw [add_comm]

theorem atomD {p : NCPolynomial k} (hp : P.Realizes p) {z : ℂ} (hz : z.im ≠ 0)
    (v : Coord k N) (x : Config k N) (i j : Ix d N) :
    HasDerivAt (fun t : ℝ => entryAtom P z i j (entryLine v x t))
      ((atomG P z x * P.actualHermitianDirections v.1 v.2 * atomG P z x) i j) 0 := by
  let L := P.evaluate z (hermitianMatricesFromEntries x)
  let V := P.actualHermitianDirections v.1 v.2
  have hu : IsUnit L := inputValid P z z hp hz hz x false
  have hd := affine_inverse_hasDerivAt L V (0:ℝ) (by simpa)
  let φ : Full d N →L[ℝ] ℂ :=
    (show Full d N →ₗ[ℝ] ℂ from
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).toContinuousLinearMap
  have he (A) : φ A = A i j := rfl
  have h := φ.hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [Function.comp_def,he,zero_smul,sub_zero,← Matrix.nonsing_inv_eq_ringInverse] at h
  simp only [entryAtom,atomG,lineEval]
  exact h

#print axioms atomD
end PolynomialWigner.Paper45
