import PolynomialWigner_Paper.Divisor
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Descent to a complex solution avoiding any prescribed complementary factor. -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open Matrix MvPolynomial
set_option maxHeartbeats 2200000
variable {k n d : ℕ} {K : Type*} [Field K] [Algebra ℂ K]

structure Point (A : Fin k → Mat d d ℂ) (n : ℕ) where
  H : Data k n ℂ
  Y : Mat d n ℂ
  C : Matrix (Fin k × Fin n) (Fin d) ℂ
  solution : Y = action A Y * H
  right : action A Y * C = 1

theorem evalInputs (φ : EntryRing k n →+* ℂ) (hφ : ∀ c, φ (C c) = c) :
    (evalTuple ((inputs k n).map φ)).toRingHom = φ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [hφ]
    exact (evalTuple ((inputs k n).map φ)).commutes c
  · rintro ⟨r,i,j⟩
    exact MvPolynomial.aeval_X _ (r,i,j)

theorem descendPoint (f : EntryRing k n →ₐ[ℂ] K) (hc : Clears f.toRingHom)
    (A : Fin k → Mat d d ℂ) (h : EntryRing k n) (hh : f h ≠ 0)
    (Y : Mat d n (EntryRing k n))
    (hs : Y.map f = action (extend A) (Y.map f) * (inputs k n).map f)
    (C' : Matrix (Fin k × Fin n) (Fin d) K) (hr : action (extend A) (Y.map f) * C' = 1) :
    ∃ P : Point A n, evalTuple P.H h ≠ 0 := by
  obtain ⟨a,ha,U,hu⟩ := liftMatrix f.toRingHom hc C'
  obtain ⟨φ,hφ,hne,hdesc⟩ := specializeAvoid f (h*a) (by rw [map_mul]; exact mul_ne_zero hh ha)
  rw [map_mul] at hne
  have han := right_ne_zero_of_mul hne
  have descend {ι κ : Type} (M N : Matrix ι κ (EntryRing k n))
      (h : M.map f.toRingHom = N.map f.toRingHom) : M.map φ = N.map φ :=
    Matrix.ext fun i j => hdesc _ _ (congrArg (fun D => D i j) h)
  let B := action (extend A) Y
  have hb : B.map f.toRingHom = action (extend A) (Y.map f) := mapEvalAction f A Y
  have hb' : B.map φ = action A (Y.map φ) := by
    have ht : (fun i => (extend A i : Mat d d (EntryRing k n)).map φ) = A :=
      funext fun i => Matrix.ext fun _ _ => hφ _
    rw [show B = action (extend A) Y from rfl,mapAction,ht]
  have hh₁ : Y.map φ = action A (Y.map φ) * (inputs k n).map φ := by
    rw [← hb',← Matrix.map_mul]
    apply descend
    rw [Matrix.map_mul,hb]
    exact hs
  have hh₂ : action A (Y.map φ) * ((φ a)⁻¹ • U.map φ) = 1 := by
    have he : (B * U).map φ = (a • (1 : Mat d d (EntryRing k n))).map φ := by
      apply descend
      rw [Matrix.map_mul,hb, hu, Matrix.mul_smul, hr]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
    rw [Matrix.map_mul,hb'] at he
    rw [Matrix.mul_smul,he]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij,han]
  refine ⟨⟨_,_,_,hh₁,hh₂⟩,?_⟩
  change (evalTuple ((inputs k n).map φ)).toRingHom h ≠ 0
  rw [evalInputs φ hφ]
  exact left_ne_zero_of_mul hne

theorem pointOnPrime (A : Fin k → Mat d d ℂ) (hi : SimpleTuple A)
    (hn : d*d+1 < n) (g h : EntryRing k n) (hg : Prime g)
    (he : monicDet A (genericTuple k n) = g*h) :
    ∃ P : Point A n, evalTuple P.H h ≠ 0 := by
  let I := Ideal.span ({g} : Set (EntryRing k n))
  haveI : I.IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  let Q := EntryRing k n ⧸ I
  let L := FractionRing Q
  let f : EntryRing k n →ₐ[ℂ] L :=
    (IsScalarTower.toAlgHom ℂ Q L).comp (Ideal.Quotient.mkₐ ℂ I)
  have hker (x) : f x = 0 ↔ g ∣ x := by
    change algebraMap Q L (Ideal.Quotient.mk I x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q L), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have hc : Clears f.toRingHom := quotientClears I
  obtain ⟨hh,Y,hs,C,hr⟩ := divisorAnalysis f A hi hn g h hg.ne_zero he hker hc
  exact descendPoint f hc A h hh Y hs C hr

theorem pointOnFactor (A : Fin k → Mat d d ℂ) (hi : SimpleTuple A)
    (hn : d*d+1 < n) (u v : EntryRing k n) (hu : ¬ IsUnit u)
    (he : monicDet A (genericTuple k n) = u*v) :
    ∃ P : Point A n, evalTuple P.H v ≠ 0 := by
  have hu' : u ≠ 0 := by
    intro hz
    have h := evalMonicDet A (0 : Data k n ℂ)
    rw [he,hz,zero_mul,map_zero] at h
    have hp : pencil (extend A) (0 : Data k n ℂ) = 1 := by
      ext i j
      simp [pencil]
    rw [hp,Matrix.det_one] at h
    exact zero_ne_one h
  obtain ⟨g,hg,w,hw⟩ := WfDvdMonoid.exists_irreducible_factor hu hu'
  obtain ⟨P,hP⟩ := pointOnPrime A hi hn g (w*v) hg.prime (by rw [he,hw,mul_assoc])
  rw [map_mul] at hP
  exact ⟨P,right_ne_zero_of_mul hP⟩

#print axioms pointOnFactor
end PolynomialWigner.Paper45.Incidence
