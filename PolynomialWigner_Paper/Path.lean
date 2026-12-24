import PolynomialWigner_Paper.Specialization
import Mathlib.RingTheory.Localization.Away.Basic

/-! Two full-rank incidence points admit a common rational parametrization.
Invert only the determinant of a matrix which specializes to the identity
at both endpoints. -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open Matrix Polynomial
set_option maxHeartbeats 1900000
variable {k n d : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
  {ι κ : Type*}

def line (B C : Matrix ι κ ℂ) : Matrix ι κ ℂ[X] :=
  fun i j => Polynomial.C (B i j) + X * Polynomial.C (C i j - B i j)

theorem endpoint₀ (B C : Matrix ι κ ℂ) : (line B C).map (evalRingHom 0) = B := by
  ext i j
  simp [line]

theorem endpoint₁ (B C : Matrix ι κ ℂ) : (line B C).map (evalRingHom 1) = C := by
  ext i j
  simp [line]

theorem specializeAction (φ : R →+* ℂ) (hφ : ∀ c, φ (algebraMap ℂ R c) = c)
    (A : Fin k → Mat d d ℂ) (Y : Mat d n R) :
    (action (extend A) Y).map φ = action A (Y.map φ) := by
  rw [mapAction]
  have he : (fun i => (extend A i : Mat d d R).map φ) = A :=
    funext fun _ => Matrix.ext fun _ _ => hφ _
  rw [he]

theorem evaluateAt (φ : R →+* ℂ) (hφ : ∀ c, φ (algebraMap ℂ R c) = c)
    (H : Data k n R) (p : EntryRing k n) :
    φ (evalTuple H p) = evalTuple (H.map φ) p := by
  have he : φ.comp (evalTuple H).toRingHom = (evalTuple (H.map φ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (evalTuple H (algebraMap ℂ _ c)) = evalTuple (H.map φ) (algebraMap ℂ _ c)
      rw [AlgHom.commutes, AlgHom.commutes,hφ]
      rfl
    · rintro ⟨r,i,j⟩
      change φ (evalTuple H (MvPolynomial.X (r,i,j))) = evalTuple _ (MvPolynomial.X (r,i,j))
      rw [evalTuple,evalTuple,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
      rfl
  exact DFunLike.congr_fun he p

variable {A : Fin k → Mat d d ℂ}

def correct (A : Fin k → Mat d d ℂ) (Y : Mat d n R) (H : Data k n R)
    (U : Matrix (Fin k × Fin n) (Fin d) R) :=
  H + U * (action (extend A) Y * U)⁻¹ * (Y - action (extend A) Y * H)

theorem correction (Y : Mat d n R) (H : Data k n R) (U : Matrix (Fin k × Fin n) (Fin d) R)
    (hi : IsUnit (action (extend A) Y * U).det) :
    Y = action (extend A) Y * correct A Y H U := by
  rw [correct, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hi, Matrix.one_mul, add_sub_cancel]

theorem correctAt (P : Point A n) (φ : R →+* ℂ) (hφ : ∀ c, φ (algebraMap ℂ R c) = c)
    (Y : Mat d n R) (H : Data k n R) (U : Matrix (Fin k × Fin n) (Fin d) R)
    (hy : Y.map φ = P.Y) (hh : H.map φ = P.H) :
    (correct A Y H U).map φ = P.H := by
  rw [correct,Matrix.map_add _ (map_add φ),Matrix.map_mul,
    Matrix.map_sub _ (map_sub φ),Matrix.map_mul,Matrix.map_mul,specializeAction φ hφ,hy,hh,
    sub_eq_zero.mpr P.solution,Matrix.mul_zero,add_zero]

theorem rightDetAt (P : Point A n) (φ : R →+* ℂ) (hφ : ∀ c, φ (algebraMap ℂ R c) = c)
    (Y : Mat d n R) (U : Matrix (Fin k × Fin n) (Fin d) R)
    (hy : Y.map φ = P.Y) (hu : U.map φ = P.C) : φ (action (extend A) Y * U).det = 1 := by
  rw [RingHom.map_det]
  change ((action (extend A) Y * U).map φ).det = _
  rw [Matrix.map_mul,specializeAction φ hφ,hy,hu,P.right,Matrix.det_one]

theorem solutionZero [IsDomain R] (hd : 0 < d) (Y : Mat d n R) (H : Data k n R)
    (U : Matrix (Fin k × Fin n) (Fin d) R) (hi : IsUnit (action (extend A) Y * U).det) :
    evalTuple (correct A Y H U) (monicDet A (genericTuple k n)) = 0 := by
  rw [evalMonicDet,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨col Y,?_,(incidence_iff _ _ _).mpr (correction _ _ _ hi)⟩
  intro hy
  have hz : Y = 0 := Matrix.ext fun i j => congrFun hy (i,j)
  have hb : action (extend A) Y = 0 := by
    ext i j
    simp [action,hz]
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [hb,Matrix.zero_mul,Matrix.det_zero (inferInstance : Nonempty (Fin d))] at hi
  exact hi.ne_zero rfl

#print axioms solutionZero

theorem specializeCorrected (P : Point A n) (q : ℂ[X])
    [Algebra ℂ[X] R] [IsScalarTower ℂ ℂ[X] R] [IsLocalization.Away q R]
    (t : ℂ) (hq : eval t q = 1) (Y : Mat d n ℂ[X]) (H : Data k n ℂ[X])
    (U : Matrix (Fin k × Fin n) (Fin d) ℂ[X])
    (hy : Y.map (evalRingHom t) = P.Y) (hh : H.map (evalRingHom t) = P.H)
    (p : EntryRing k n)
    (hp : evalTuple (correct A (Y.map (algebraMap ℂ[X] R)) (H.map (algebraMap ℂ[X] R))
      (U.map (algebraMap ℂ[X] R))) p = 0) :
    evalTuple P.H p = 0 := by
  have hu : IsUnit (evalRingHom t q) := by
    change IsUnit (eval t q)
    rw [hq]
    exact isUnit_one
  let φ : R →+* ℂ := IsLocalization.Away.lift q hu
  have hf (x : ℂ[X]) : φ (algebraMap ℂ[X] R x) = evalRingHom t x :=
    IsLocalization.Away.lift_eq q hu x
  have hs (c : ℂ) : φ (algebraMap ℂ R c) = c := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] R,hf]
    simp
  have hx {a b : Type} (M : Matrix a b ℂ[X]) :
      (M.map (algebraMap ℂ[X] R)).map φ = M.map (evalRingHom t) :=
    Matrix.ext fun _ _ => hf _
  have he := congrArg φ hp
  rw [map_zero,evaluateAt φ hs,correctAt P φ hs _ _ _ ((hx _).trans hy) ((hx _).trans hh)] at he
  exact he

theorem pathDichotomy (hd : 0 < d) (u v : EntryRing k n)
    (he : monicDet A (genericTuple k n) = u * v) (P Q : Point A n) :
    evalTuple P.H u = 0 ∨ evalTuple Q.H v = 0 := by
  let Y := line P.Y Q.Y
  let H := line P.H Q.H
  let U := line P.C Q.C
  let B := action (extend A) Y
  let q := (B * U).det
  have h0 : eval 0 q = 1 :=
    rightDetAt P (evalRingHom 0) (by intro c; simp) Y U (endpoint₀ _ _) (endpoint₀ _ _)
  have h1 : eval 1 q = 1 :=
    rightDetAt Q (evalRingHom 1) (by intro c; simp) Y U (endpoint₁ _ _) (endpoint₁ _ _)
  have hq : q ≠ 0 := fun h => zero_ne_one (by simpa only [h,eval_zero] using h0)
  let S := Localization.Away q
  letI : IsDomain S := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hq)
  let f := algebraMap ℂ[X] S
  have hB : B.map f = action (extend A) (Y.map f) := by
    have ha : (fun r => (extend A r : Mat d d ℂ[X]).map f) = (extend A : Fin k → Mat d d S) := by
      funext r
      exact Matrix.ext fun i j => (IsScalarTower.algebraMap_apply ℂ ℂ[X] S (A r i j)).symm
    unfold B
    rw [mapAction,ha]
  have hi : IsUnit (action (extend A) (Y.map f) * U.map f).det := by
    rw [← hB,← Matrix.map_mul]
    have hh : IsUnit (f q) := IsLocalization.Away.algebraMap_isUnit q
    unfold q at hh
    rw [RingHom.map_det] at hh
    exact hh
  have hz := solutionZero hd (Y.map f) (H.map f) (U.map f) hi
  rw [he,map_mul,mul_eq_zero] at hz
  exact hz.imp (specializeCorrected (R:=S) P q 0 h0 Y H U (endpoint₀ _ _) (endpoint₀ _ _) u)
    (specializeCorrected (R:=S) Q q 1 h1 Y H U (endpoint₁ _ _) (endpoint₁ _ _) v)

#print axioms pathDichotomy
end PolynomialWigner.Paper45.Incidence
