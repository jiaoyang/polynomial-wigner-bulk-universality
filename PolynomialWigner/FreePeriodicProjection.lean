import PolynomialWigner.FreePeriodicWeight

/-! The periodic extremal-word projection. On polynomials whose word weights
are bounded by t it is an actual algebra homomorphism into ℂ[X]. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ}
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

def freePeriodicAllowed (t : ℝ) (w : List (Fin k)) : Prop :=
  w=[] ∨ freePeriodicWeight w≤t

def freePeriodicExtremal (t : ℝ) (w : List (Fin k)) : Prop :=
  w=[] ∨ freePeriodicWeight w=t

lemma freePeriodicAllowed_append (hk : 0<k) (t : ℝ) (u v : List (Fin k))
    (hu : freePeriodicAllowed t u) (hv : freePeriodicAllowed t v) :
    freePeriodicAllowed t (u++v) := by
  by_cases hu0 : u=[]
  · simpa only [hu0,List.nil_append] using hv
  by_cases hv0 : v=[]
  · simpa only [hv0,List.append_nil] using hu
  exact Or.inr (freePeriodicWeight_append_le_eq hk u v hu0 hv0 t
    (hu.resolve_left hu0) (hv.resolve_left hv0)).1

lemma freePeriodicExtremal_append (hk : 0<k) (t : ℝ) (u v : List (Fin k))
    (hu : freePeriodicAllowed t u) (hv : freePeriodicAllowed t v) :
    freePeriodicExtremal t (u++v) ↔ freePeriodicExtremal t u ∧ freePeriodicExtremal t v := by
  by_cases hu0 : u=[]
  · simp [freePeriodicExtremal,hu0]
  by_cases hv0 : v=[]
  · simp [freePeriodicExtremal,hv0]
  simpa only [freePeriodicExtremal,List.append_eq_nil_iff,hu0,hv0,false_and,
    false_or] using (freePeriodicWeight_append_le_eq hk u v hu0 hv0 t
    (hu.resolve_left hu0) (hv.resolve_left hv0)).2

def freePeriodicSupported (t : ℝ) (p : NCPolynomial k) : Prop :=
  ∀w : List (Fin k),freeCoefficients p w≠0 → freePeriodicAllowed t w

lemma freePeriodicSupported_scalar (t : ℝ) (z : ℂ) :
    freePeriodicSupported (k:=k) t (algebraMap ℂ _ z) := by
  intro w hw
  by_cases he : w=[]
  · exact Or.inl he
  exfalso
  apply hw
  rw [freeCoefficients_algebraMap]
  simp [Finsupp.single_apply,he,Ne.symm he]

lemma freePeriodicSupported_add (t : ℝ) (p q : NCPolynomial k)
    (hp : freePeriodicSupported t p) (hq : freePeriodicSupported t q) :
    freePeriodicSupported t (p+q) := by
  intro w hw
  by_cases hpw : freeCoefficients p w=0
  · apply hq w
    have hc : freeCoefficients (p+q) w=freeCoefficients p w+freeCoefficients q w := by
      change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p+q)) w=_
      rw [map_add]
      rfl
    simpa only [hc,hpw,zero_add] using hw
  · exact hp w hpw

lemma freePeriodicSupported_mul (hk : 0<k) (t : ℝ) (p q : NCPolynomial k)
    (hp : freePeriodicSupported t p) (hq : freePeriodicSupported t q) :
    freePeriodicSupported t (p*q) := by
  intro w hw
  by_contra hn
  apply hw
  rw [freeCoefficients_mul]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  apply if_neg
  intro he
  apply hn
  rw [←he]
  exact freePeriodicAllowed_append hk t u v
    (hp u (Finsupp.mem_support_iff.mp hu)) (hq v (Finsupp.mem_support_iff.mp hv))

def freePeriodicSubalgebra (hk : 0<k) (t : ℝ) : Subalgebra ℂ (NCPolynomial k) where
  carrier := {p | freePeriodicSupported t p}
  zero_mem' := by simpa using freePeriodicSupported_scalar (k:=k) t 0
  one_mem' := by simpa using freePeriodicSupported_scalar (k:=k) t 1
  add_mem' := fun hp hq => freePeriodicSupported_add t _ _ hp hq
  mul_mem' := fun hp hq => freePeriodicSupported_mul hk t _ _ hp hq
  algebraMap_mem' := freePeriodicSupported_scalar t

def freePeriodicWordImage (t : ℝ) (w : List (Fin k)) : Polynomial ℂ :=
  if freePeriodicExtremal t w then Polynomial.X^w.length else 0

lemma freePeriodicWordImage_nil (t : ℝ) : freePeriodicWordImage (k:=k) t []=1 := by
  simp [freePeriodicWordImage,freePeriodicExtremal]

lemma freePeriodicWordImage_append (hk : 0<k) (t : ℝ) (u v : List (Fin k))
    (hu : freePeriodicAllowed t u) (hv : freePeriodicAllowed t v) :
    freePeriodicWordImage t (u++v)=freePeriodicWordImage t u*freePeriodicWordImage t v := by
  simp only [freePeriodicWordImage,freePeriodicExtremal_append hk t u v hu hv,List.length_append,pow_add]
  split_ifs <;> simp_all

def freePeriodicProjection (t : ℝ) : NCPolynomial k →+ Polynomial ℂ :=
  (MonoidAlgebra.liftNC Polynomial.C.toAddMonoidHom (freePeriodicWordImage t)).comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAddMonoidHom

lemma freePeriodicProjection_scalar (t : ℝ) (z : ℂ) :
    freePeriodicProjection (k:=k) t (algebraMap ℂ _ z)=Polynomial.C z := by
  change MonoidAlgebra.liftNC _ _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (algebraMap ℂ (NCPolynomial k) z))=_
  rw [AlgEquiv.commutes]
  change MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single ([]:FreeMonoid (Fin k)) z)=_
  rw [MonoidAlgebra.liftNC_single,freePeriodicWordImage_nil,mul_one]
  rfl

lemma freePeriodicProjection_mul (hk : 0<k) (t : ℝ) (p q : NCPolynomial k)
    (hp : freePeriodicSupported t p) (hq : freePeriodicSupported t q) :
    freePeriodicProjection t (p*q)=freePeriodicProjection t p*freePeriodicProjection t q := by
  change MonoidAlgebra.liftNC _ _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p*q))=_
  rw [map_mul]
  simp_rw [MonoidAlgebra.mul_def,map_finsuppSum,MonoidAlgebra.liftNC_single]
  change (freeCoefficients p).sum (fun u a =>(freeCoefficients q).sum (fun v b =>
    Polynomial.C (a*b)*freePeriodicWordImage t (u++v)))=_
  change _=((freeCoefficients p).sum (fun u a =>Polynomial.C a*freePeriodicWordImage t u))*
    ((freeCoefficients q).sum (fun v b =>Polynomial.C b*freePeriodicWordImage t v))
  rw [Finsupp.sum_mul]
  apply Finsupp.sum_congr
  intro u hu
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro v hv
  rw [map_mul,freePeriodicWordImage_append hk t u v
    (hp u (Finsupp.mem_support_iff.mp hu)) (hq v (Finsupp.mem_support_iff.mp hv))]
  ring

/-- An actual polynomial-valued algebra homomorphism on the periodic-word
subalgebra. Its multiplicativity was proved coefficient by coefficient. -/
def freePeriodicProjectionHom (hk : 0<k) (t : ℝ) :
    freePeriodicSubalgebra hk t →ₐ[ℂ] Polynomial ℂ where
  toFun p := freePeriodicProjection t p.val
  map_zero' := map_zero _
  map_one' := by simpa using freePeriodicProjection_scalar (k:=k) t 1
  map_add' p q := map_add _ p.val q.val
  map_mul' p q := freePeriodicProjection_mul hk t p.val q.val p.property q.property
  commutes' z := freePeriodicProjection_scalar t z

lemma freePeriodicProjection_apply (t : ℝ) (p : NCPolynomial k) :
    freePeriodicProjection t p=(freeCoefficients p).sum
      (fun w z=>Polynomial.C z*freePeriodicWordImage t w) := rfl

/-- A selected nonempty word cannot cancel under the projection: equal
periodic weight and equal length already determine the word. -/
theorem freePeriodicProjection_coeff (hk : 0<k) (p : NCPolynomial k)
    (w : List (Fin k)) (hw : w≠[]) :
    (freePeriodicProjection (freePeriodicWeight w) p).coeff w.length=freeCoefficients p w := by
  classical
  rw [freePeriodicProjection_apply]
  simp only [Finsupp.sum,Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single w]
  · simp [freePeriodicWordImage,freePeriodicExtremal,Polynomial.coeff_C_mul]
  · intro v hv hvw
    by_cases he : freePeriodicExtremal (freePeriodicWeight w) v
    · by_cases hlen : v.length=w.length
      · have hv0 : v≠[] := by intro h; rw [h,List.length_nil] at hlen; exact hw (List.length_eq_zero_iff.mp hlen.symm)
        have hv_eq := freePeriodicWeight_injective_of_length hk v w hlen (he.resolve_left hv0)
        exact (hvw hv_eq).elim
      · simp [freePeriodicWordImage,he,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hlen,Ne.symm hlen]
    · simp [freePeriodicWordImage,he]
  · intro hn
    simp [Finsupp.not_mem_support_iff.mp hn]

theorem freePeriodicProjection_nonconstant (hk : 0<k) (p : NCPolynomial k)
    (w : List (Fin k)) (hw : w≠[]) (hc : freeCoefficients p w≠0) :
    ∀z : ℂ,freePeriodicProjection (freePeriodicWeight w) p≠Polynomial.C z := by
  intro z he
  have hh := congrArg (fun f : Polynomial ℂ=>f.coeff w.length) he
  dsimp only at hh
  rw [freePeriodicProjection_coeff hk p w hw] at hh
  apply hc
  simpa [Polynomial.coeff_C,show w.length≠0 by simpa using hw] using hh

end PolynomialWigner
