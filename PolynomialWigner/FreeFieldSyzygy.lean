import PolynomialWigner.FreeFieldWeakAlgorithm
import Mathlib.Algebra.Algebra.Opposite

/-! Principal relation modules over free algebras. The generating relation is
constructed by the terminating two-term division algorithm, and comes with a
left Bézout certificate. This holds over every coefficient field. -/
noncomputable section
namespace PolynomialWigner.FreeField
variable {F : Type*} [Field F] {k : ℕ}

/-- The kernel of a dependent two-entry row over a free algebra is generated
by one left-comaximal relation. -/
theorem freePolynomial_right_syzygy (a b x y : FreeAlgebra F (Fin k))
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0) (hrel : a*x=b*y) :
    ∃x₀ y₀ u v : FreeAlgebra F (Fin k),
      x₀≠0 ∧ y₀≠0 ∧ a*x₀=b*y₀ ∧ u*x₀+v*y₀=1 ∧
      ∀s t : FreeAlgebra F (Fin k), a*s=b*t →
        ∃r : FreeAlgebra F (Fin k), s=x₀*r ∧ t=y₀*r := by
  induction hn : freeDegree b using Nat.strong_induction_on generalizing a b x y with
  | h n ih =>
    obtain ⟨c,r,he,hr⟩ := freePolynomial_right_dependent_division a b x y ha hb hx hy hrel
    by_cases hz : r=0
    · have hac : a=b*c := by simpa [hz] using he
      have hc : c≠0 := by intro h; apply ha; simp [hac,h]
      refine ⟨1,c,1,0,one_ne_zero,hc,by simpa using hac,by simp,?_⟩
      intro s t hst
      refine ⟨s,by simp,?_⟩
      apply mul_left_cancel₀ hb
      simpa only [mul_assoc] using hst.symm.trans (congrArg (fun z=>z*s) hac)
    have hsmall : freeDegree r<freeDegree b := hr.resolve_left hz
    have hnew : b*(y-c*x)=r*x := by
      calc
        _ = b*y-(b*c)*x := by noncomm_ring
        _ = a*x-(b*c)*x := by rw [hrel]
        _ = r*x := by rw [he]; noncomm_ring
    have hy' : y-c*x≠0 := by
      intro hzero
      apply mul_ne_zero hz hx
      rw [←hnew,hzero,mul_zero]
    obtain ⟨u₀,v₀,l,m,hu₀,hv₀,huv,hlm,hgen⟩ :=
      ih (freeDegree r) (by omega) b r (y-c*x) x hb hz hy' hx hnew rfl
    have hrel' : a*v₀=b*(u₀+c*v₀) := by
      rw [he,add_mul,←huv]
      noncomm_ring
    have hy₀ : u₀+c*v₀≠0 := by
      intro hzero
      apply mul_ne_zero ha hv₀
      rw [hrel',hzero,mul_zero]
    refine ⟨v₀,u₀+c*v₀,m-l*c,l,hv₀,hy₀,hrel',?_,?_⟩
    · calc
        _ = l*u₀+m*v₀ := by noncomm_ring
        _ = 1 := hlm
    · intro s t hst
      have hst' : b*(t-c*s)=r*s := by
        calc
          _ = b*t-(b*c)*s := by noncomm_ring
          _ = a*s-(b*c)*s := by rw [hst]
          _ = r*s := by rw [he]; noncomm_ring
      obtain ⟨z,hz₁,hz₂⟩ := hgen (t-c*s) s hst'
      refine ⟨z,hz₂,?_⟩
      have ht := sub_eq_iff_eq_add.mp hz₁
      rw [hz₂] at ht
      exact ht.trans (by noncomm_ring)

/-- Word reversal, as an anti-homomorphism fixing every coefficient and
generator. It supplies left/right symmetry without a separate algorithm. -/
def freeReverseHom : FreeAlgebra F (Fin k) →ₐ[F] (FreeAlgebra F (Fin k))ᵐᵒᵖ :=
  FreeAlgebra.lift F (fun i=>MulOpposite.op (FreeAlgebra.ι F i))

def freeReverse (a : FreeAlgebra F (Fin k)) : FreeAlgebra F (Fin k) :=
  MulOpposite.unop (freeReverseHom a)

@[simp] theorem freeReverse_scalar (z : F) :
    freeReverse (algebraMap F (FreeAlgebra F (Fin k)) z)=algebraMap F _ z := by
  simp [freeReverse]

@[simp] theorem freeReverse_generator (i : Fin k) :
    freeReverse (FreeAlgebra.ι F i)=FreeAlgebra.ι F i := by
  simp [freeReverse,freeReverseHom]

@[simp] theorem freeReverse_mul (a b : FreeAlgebra F (Fin k)) :
    freeReverse (a*b)=freeReverse b*freeReverse a := by
  simp [freeReverse]

@[simp] theorem freeReverse_add (a b : FreeAlgebra F (Fin k)) :
    freeReverse (a+b)=freeReverse a+freeReverse b := by
  simp [freeReverse]

@[simp] theorem freeReverse_zero : freeReverse (0 : FreeAlgebra F (Fin k))=0 := by
  simp [freeReverse]

@[simp] theorem freeReverse_one : freeReverse (1 : FreeAlgebra F (Fin k))=1 := by
  simp [freeReverse]

@[simp] theorem freeReverse_reverse (a : FreeAlgebra F (Fin k)) :
    freeReverse (freeReverse a)=a := by
  induction a using FreeAlgebra.induction with
  | grade0 z => simp
  | grade1 i => simp
  | mul a b ha hb => simp [ha,hb]
  | add a b ha hb => simp [ha,hb]

theorem freeReverse_injective : Function.Injective (freeReverse (F:=F) (k:=k)) :=
  Function.LeftInverse.injective freeReverse_reverse

@[simp] theorem freeReverse_ne_zero {a : FreeAlgebra F (Fin k)} : freeReverse a≠0 ↔ a≠0 :=
  (freeReverse_injective.eq_iff' freeReverse_zero).not

theorem freePolynomial_left_bezout (a b x y : FreeAlgebra F (Fin k))
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0) (hrel : x*a=y*b) :
    ∃d u v a' b' : FreeAlgebra F (Fin k),
      d≠0 ∧ d=u*a+v*b ∧ a=a'*d ∧ b=b'*d := by
  have he := congrArg freeReverse hrel
  simp only [freeReverse_mul] at he
  obtain ⟨d,u,v,a',b',hd,hd',ha',hb'⟩ := freePolynomial_right_bezout
    (freeReverse a) (freeReverse b) (freeReverse x) (freeReverse y)
    (freeReverse_ne_zero.mpr ha) (freeReverse_ne_zero.mpr hb)
    (freeReverse_ne_zero.mpr hx) (freeReverse_ne_zero.mpr hy) he
  refine ⟨freeReverse d,freeReverse u,freeReverse v,freeReverse a',freeReverse b',
    freeReverse_ne_zero.mpr hd,?_,?_,?_⟩
  · simpa using congrArg freeReverse hd'
  · simpa using congrArg freeReverse ha'
  · simpa using congrArg freeReverse hb'

theorem freePolynomial_left_syzygy (a b x y : FreeAlgebra F (Fin k))
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0) (hrel : x*a=y*b) :
    ∃x₀ y₀ u v : FreeAlgebra F (Fin k),
      x₀≠0 ∧ y₀≠0 ∧ x₀*a=y₀*b ∧ x₀*u+y₀*v=1 ∧
      ∀s t : FreeAlgebra F (Fin k), s*a=t*b →
        ∃r : FreeAlgebra F (Fin k), s=r*x₀ ∧ t=r*y₀ := by
  have he := congrArg freeReverse hrel
  simp only [freeReverse_mul] at he
  obtain ⟨x₀,y₀,u,v,hx₀,hy₀,hrel₀,hcop,hgen⟩ := freePolynomial_right_syzygy
    (freeReverse a) (freeReverse b) (freeReverse x) (freeReverse y)
    (freeReverse_ne_zero.mpr ha) (freeReverse_ne_zero.mpr hb)
    (freeReverse_ne_zero.mpr hx) (freeReverse_ne_zero.mpr hy) he
  refine ⟨freeReverse x₀,freeReverse y₀,freeReverse u,freeReverse v,
    freeReverse_ne_zero.mpr hx₀,freeReverse_ne_zero.mpr hy₀,?_,?_,?_⟩
  · simpa using congrArg freeReverse hrel₀
  · simpa using congrArg freeReverse hcop
  · intro s t hst
    have hst' := congrArg freeReverse hst
    simp only [freeReverse_mul] at hst'
    obtain ⟨r,hr₁,hr₂⟩ := hgen (freeReverse s) (freeReverse t) hst'
    exact ⟨freeReverse r,by simpa using congrArg freeReverse hr₁,
      by simpa using congrArg freeReverse hr₂⟩

/-- A right-comaximal relation generates every left relation on its two
right-hand factors. This is the exact least-common-multiple property used in
specializing polynomial families of coprime relations. -/
theorem right_comaximal_relation_universal (a b x y u v : FreeAlgebra F (Fin k))
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0)
    (hrel : a*x=b*y) (hcop : a*u+b*v=1)
    (s t : FreeAlgebra F (Fin k)) (hst : s*x=t*y) :
    ∃r : FreeAlgebra F (Fin k), s=r*a ∧ t=r*b := by
  obtain ⟨a₀,b₀,l,m,ha₀,hb₀,hab,hlm,hgen⟩ :=
    freePolynomial_left_syzygy x y a b hx hy ha hb hrel
  obtain ⟨c,hca,hcb⟩ := hgen a b hrel
  obtain ⟨d,hds,hdt⟩ := hgen s t hst
  let e := a₀*u+b₀*v
  have hce : c*e=1 := by
    dsimp [e]
    rw [mul_add,←mul_assoc,←hca,←mul_assoc,←hcb,hcop]
  have he : e≠0 := by intro hz; simpa [hz] using hce
  have hec : e*c=1 := by
    apply mul_right_cancel₀ he
    rw [mul_assoc,hce,mul_one,one_mul]
  refine ⟨d*e,?_,?_⟩
  · rw [hds,hca,mul_assoc,←mul_assoc e c,hec,one_mul]
  · rw [hdt,hcb,mul_assoc,←mul_assoc e c,hec,one_mul]

theorem right_comaximal_relation_universal_of_ne_zero_pair
    (a b x y u v : FreeAlgebra F (Fin k))
    (hxy : x≠0 ∨ y≠0) (hrel : a*x=b*y) (hcop : a*u+b*v=1)
    (s t : FreeAlgebra F (Fin k)) (hst : s*x=t*y) :
    ∃r : FreeAlgebra F (Fin k), s=r*a ∧ t=r*b := by
  by_cases hx : x=0
  · have hy : y≠0 := hxy.resolve_left (not_not.mpr hx)
    have hb : b=0 := (mul_eq_zero.mp (by simpa [hx] using hrel.symm)).resolve_right hy
    have ht : t=0 := (mul_eq_zero.mp (by simpa [hx] using hst.symm)).resolve_right hy
    have hau : a*u=1 := by simpa [hb] using hcop
    have hu : u≠0 := by intro hz; simp [hz] at hau
    have hua : u*a=1 := by
      apply mul_right_cancel₀ hu
      rw [mul_assoc,hau,mul_one,one_mul]
    exact ⟨s*u,by rw [mul_assoc,hua,mul_one],by simp [ht,hb]⟩
  by_cases hy : y=0
  · have ha : a=0 := (mul_eq_zero.mp (by simpa [hy] using hrel)).resolve_right hx
    have hs : s=0 := (mul_eq_zero.mp (by simpa [hy] using hst)).resolve_right hx
    have hbv : b*v=1 := by simpa [ha] using hcop
    have hv : v≠0 := by intro hz; simp [hz] at hbv
    have hvb : v*b=1 := by
      apply mul_right_cancel₀ hv
      rw [mul_assoc,hbv,mul_one,one_mul]
    exact ⟨t*v,by simp [hs,ha],by rw [mul_assoc,hvb,mul_one]⟩
  have ha : a≠0 := by
    intro hz
    have hb : b=0 := (mul_eq_zero.mp (by simpa [hz] using hrel.symm)).resolve_right hy
    simp [hz,hb] at hcop
  have hb : b≠0 := by
    intro hz
    have ha' : a=0 := (mul_eq_zero.mp (by simpa [hz] using hrel)).resolve_right hx
    exact ha ha'
  exact right_comaximal_relation_universal a b x y u v ha hb hx hy hrel hcop s t hst

end PolynomialWigner.FreeField
