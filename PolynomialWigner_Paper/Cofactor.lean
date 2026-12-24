import PolynomialWigner_Paper.IncidenceRank

/-! A simple-divisor criterion using a single replacement column.
All computations are over the original domain or the residue field. -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open scoped Matrix
open Matrix
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K R : Type*} [Field K] [CommRing R]

theorem replacement (M : Matrix ι ι K) (b y : ι → K) (hy : M *ᵥ y = 0)
    (hs : ∀ z, ∃ x, ∃ t : K, M *ᵥ x - t • b = z)
    (i : ι) (hi : y i ≠ 0) : (M.updateCol i b).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro z
  obtain ⟨x,t,rfl⟩ := hs z
  let u := x - (x i / y i) • y
  have hu : u i = 0 := by
    simp only [u,Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi,sub_self]
  have hx : M.updateCol i b *ᵥ u = M *ᵥ u := by
    funext j
    apply Finset.sum_congr rfl
    intro a _
    by_cases e : a = i
    · rw [e,hu,mul_zero,mul_zero]
    · simp only [Matrix.updateCol_ne e]
  have he : M.updateCol i b *ᵥ Pi.single i 1 = b := by
    rw [Matrix.mulVec_single_one]
    funext j
    simp
  refine ⟨u - t • Pi.single i 1,?_⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul,hx,he]
  unfold u
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hy,smul_zero,sub_zero]

theorem cofactorEquation [IsDomain R] (M : Matrix ι ι R) (y b : ι → R) (g h : R)
    (hg : g ≠ 0) (hM : M.det = g * h) (hy : M *ᵥ y = g • b) (i : ι) :
    (M.updateCol i b).det = h * y i := by
  have he := congrArg (fun x => M.adjugate *ᵥ x) hy
  dsimp only at he
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    Matrix.mulVec_smul, ← Matrix.cramer_eq_adjugate_mulVec,hM] at he
  have hx := congrFun he i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc,Matrix.cramer_apply] at hx
  exact mul_left_cancel₀ hg hx.symm

theorem cofactorSurvives [IsDomain R] (f : R →+* K) (M : Matrix ι ι R) (y b : ι → R)
    (g h : R) (hg : g ≠ 0) (hM : M.det = g * h) (hy : M *ᵥ y = g • b)
    (hy' : f ∘ y ≠ 0) (hk : M.map f *ᵥ (f ∘ y) = 0)
    (hs : ∀ z, ∃ x, ∃ t : K, M.map f *ᵥ x - t • (f ∘ b) = z) : f h ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy'
  have hn := replacement _ _ _ hk hs i hi
  have he : (M.map f).updateCol i (f ∘ b) = f.mapMatrix (M.updateCol i b) := by
    ext a j
    change _ = f (M.updateCol i b a j)
    by_cases ha : j = i <;> simp [Matrix.updateCol_apply,ha]
  rw [he, ← RingHom.map_det,cofactorEquation M y b g h hg hM hy,map_mul] at hn
  exact left_ne_zero_of_mul hn

variable {k d n r : ℕ}

theorem actionRightInverse (A : Fin k → Mat d d K) (Y : Mat d n K)
    (H : Data k n K) (h : Y = action A Y * H) (hr : space Y = ⊤) :
    ∃ C, action A Y * C = (1 : Mat d d K) := by
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  intro y
  exact space_le A Y H h (show y ∈ space Y by rw [hr]; trivial)

theorem spanning (A : Fin k → Mat d d K) (H : Data k n K) (U : Mat d r K) (V : Mat r n K)
    (b : Mat d n K) (h : U * V = action A (U * V) * H) (hr : space (U * V) = ⊤)
    (hd : ∀ X : Data k n K, action A (U * V) * X ∈
      LinearMap.range ((linearized A H b).comp (tangent U V))) :
    ∀ z : Ind d n → K, ∃ x, ∃ t : K, pencil A H *ᵥ x - t • col b = z := by
  obtain ⟨C,hc⟩ := actionRightInverse A _ _ h hr
  intro z
  have hz := hd (C * unpack z)
  rw [← Matrix.mul_assoc,hc,Matrix.one_mul] at hz
  obtain ⟨u,hu⟩ := hz
  let v := tangent U V u
  refine ⟨col v.1,v.2,?_⟩
  rw [kernelEquation]
  exact congrArg col hu

#print axioms cofactorSurvives
#print axioms spanning
end PolynomialWigner.Paper45.Incidence
