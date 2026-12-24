import PolynomialWigner.FreeScalarExtension

/-! Moving a central polynomial parameter between the coefficient ring and an
outer polynomial ring. The equivalence is proved from the two universal
properties and fixes all free generators. -/
noncomputable section
namespace PolynomialWigner.FreeField
open Polynomial
variable {k : ℕ}

def freePolynomialParameterAlgebra (k : ℕ) :
    Algebra (Polynomial ℂ) (Polynomial (NCPolynomial k)) :=
  (Polynomial.mapRingHom (algebraMap ℂ (NCPolynomial k))).toAlgebra'
    (fun f a=>(freeScalarPolynomial_commute f a).eq)

attribute [local instance] freePolynomialParameterAlgebra

def freePolynomialFlatten :
    FreeAlgebra (Polynomial ℂ) (Fin k) →ₐ[Polynomial ℂ] Polynomial (NCPolynomial k) :=
  FreeAlgebra.lift (Polynomial ℂ) (fun i=>C (FreeAlgebra.ι ℂ i))

def freePolynomialUnflatten :
    Polynomial (NCPolynomial k) →+* FreeAlgebra (Polynomial ℂ) (Fin k) :=
  Polynomial.eval₂RingHom' freeCoefficientExtension
    (algebraMap (Polynomial ℂ) (FreeAlgebra (Polynomial ℂ) (Fin k)) X)
    (fun a=>Algebra.commute_algebraMap_right X (freeCoefficientExtension a))

@[simp] theorem freePolynomialFlatten_scalar (f : Polynomial ℂ) :
    freePolynomialFlatten (algebraMap (Polynomial ℂ) (FreeAlgebra (Polynomial ℂ) (Fin k)) f)=
      f.map (algebraMap ℂ (NCPolynomial k)) := freePolynomialFlatten.commutes f

@[simp] theorem freePolynomialFlatten_generator (i : Fin k) :
    freePolynomialFlatten (FreeAlgebra.ι (Polynomial ℂ) i)=C (FreeAlgebra.ι ℂ i) := by
  simp [freePolynomialFlatten]

@[simp] theorem freePolynomialUnflatten_C (a : NCPolynomial k) :
    freePolynomialUnflatten (C a)=freeCoefficientExtension a := by
  simp [freePolynomialUnflatten,eval₂RingHom']

@[simp] theorem freePolynomialUnflatten_X :
    freePolynomialUnflatten (k:=k) X=
      algebraMap (Polynomial ℂ) (FreeAlgebra (Polynomial ℂ) (Fin k)) X := by
  simp [freePolynomialUnflatten,eval₂RingHom']

@[simp] theorem freePolynomialFlatten_extension (a : NCPolynomial k) :
    freePolynomialFlatten (freeCoefficientExtension a)=C a := by
  induction a using FreeAlgebra.induction with
  | grade0 z => simp
  | grade1 i => simp
  | mul a b ha hb => simp [map_mul,ha,hb]
  | add a b ha hb => simp [map_add,ha,hb]

@[simp] theorem freePolynomialUnflatten_map (f : Polynomial ℂ) :
    freePolynomialUnflatten (k:=k) (f.map (algebraMap ℂ _))=
      algebraMap (Polynomial ℂ) (FreeAlgebra (Polynomial ℂ) (Fin k)) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add,hf,hg]
  | monomial n z =>
    rw [map_monomial,←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simp only [freePolynomialUnflatten_C,freeCoefficientExtension_scalar,freePolynomialUnflatten_X]
    rw [←map_pow,←map_mul]
    change algebraMap (Polynomial ℂ) (FreeAlgebra (Polynomial ℂ) (Fin k)) (C z*X^n)=_
    rw [C_mul_X_pow_eq_monomial]

@[simp] theorem freePolynomialFlatten_unflatten (a : Polynomial (NCPolynomial k)) :
    freePolynomialFlatten (freePolynomialUnflatten a)=a := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add,ha,hb]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simp

@[simp] theorem freePolynomialUnflatten_flatten (a : FreeAlgebra (Polynomial ℂ) (Fin k)) :
    freePolynomialUnflatten (freePolynomialFlatten a)=a := by
  induction a using FreeAlgebra.induction with
  | grade0 f => simp
  | grade1 i => simp
  | mul a b ha hb => simp [map_mul,ha,hb]
  | add a b ha hb => simp [map_add,ha,hb]

def freePolynomialCoefficientSwap :
    FreeAlgebra (Polynomial ℂ) (Fin k) ≃+* Polynomial (NCPolynomial k) :=
  RingEquiv.ofRingHom freePolynomialFlatten.toRingHom freePolynomialUnflatten
    (RingHom.ext freePolynomialFlatten_unflatten) (RingHom.ext freePolynomialUnflatten_flatten)

end PolynomialWigner.FreeField
