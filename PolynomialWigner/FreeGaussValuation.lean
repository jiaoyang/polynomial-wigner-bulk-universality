import PolynomialWigner.FreeFieldWeakAlgorithm
import Mathlib.RingTheory.Valuation.Basic

/-! The coefficient Gauss valuation on an actual free algebra. A maximal
valued coefficient of maximal word length gives a unique dominant split in
the product, proving multiplicativity without residue-field assumptions. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.FreeField
variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] {k : ℕ}

def gaussValue (v : Valuation F Γ₀) (p : FreeAlgebra F (Fin k)) : Γ₀ :=
  (freeCoefficients p).support.sup (fun w=>v (freeCoefficients p w))

theorem coefficient_value_le_gauss (v : Valuation F Γ₀) (p : FreeAlgebra F (Fin k))
    (w : List (Fin k)) : v (freeCoefficients p w)≤gaussValue v p := by
  classical
  by_cases hw : freeCoefficients p w=0
  · simp only [hw,map_zero]
    exact zero_le'
  · exact Finset.le_sup (f:=fun w=>v (freeCoefficients p w)) (Finsupp.mem_support_iff.mpr hw)

@[simp] theorem gaussValue_zero (v : Valuation F Γ₀) :
    gaussValue v (0 : FreeAlgebra F (Fin k))=0 := by
  simp [gaussValue,freeCoefficients,bot_eq_zero'']

theorem gaussValue_ne_zero (v : Valuation F Γ₀) (p : FreeAlgebra F (Fin k)) (hp : p≠0) :
    gaussValue v p≠0 := by
  intro hz
  have hc : freeCoefficients p=0 := by
    ext w
    apply v.zero_iff.mp
    have h := coefficient_value_le_gauss v p w
    rw [hz] at h
    exact le_antisymm h zero_le'
  exact hp ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=F) (X:=Fin k)).injective
    (hc.trans (map_zero _).symm))

/-- Choose a maximal-valued coefficient, maximizing length among all ties.
Length alone suffices to isolate its product coefficient. -/
theorem exists_gauss_word (v : Valuation F Γ₀) (p : FreeAlgebra F (Fin k)) (hp : p≠0) :
    ∃u : List (Fin k), freeCoefficients p u≠0 ∧
      v (freeCoefficients p u)=gaussValue v p ∧
      ∀w : List (Fin k),v (freeCoefficients p w)=gaussValue v p → w.length≤u.length := by
  classical
  have hs : (freeCoefficients p).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro hz
    exact hp ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=F) (X:=Fin k)).injective
      (hz.trans (map_zero _).symm)))
  obtain ⟨a,ha,he⟩ := (freeCoefficients p).support.exists_mem_eq_sup hs
    (fun w=>v (freeCoefficients p w))
  let t := (freeCoefficients p).support.filter (fun w=>v (freeCoefficients p w)=gaussValue v p)
  have ht : t.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,he.symm⟩⟩
  obtain ⟨u,hu,hulen⟩ := t.exists_mem_eq_sup ht List.length
  refine ⟨u,Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hu).1,
    (Finset.mem_filter.mp hu).2,?_⟩
  intro w hw
  have hw0 : freeCoefficients p w≠0 := by
    intro hz
    rw [hz,map_zero] at hw
    exact gaussValue_ne_zero v p hp hw.symm
  have hwt : w∈t := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hw0,hw⟩
  exact (Finset.le_sup (f:=List.length) hwt).trans_eq hulen

/-- The ultrametric inequality gives the product upper bound coefficientwise. -/
theorem gaussValue_mul_le (v : Valuation F Γ₀) (p q : FreeAlgebra F (Fin k)) :
    gaussValue v (p*q)≤gaussValue v p*gaussValue v q := by
  classical
  apply Finset.sup_le
  intro w hw
  rw [freeCoefficients_mul]
  apply v.map_sum_le
  intro a ha
  apply v.map_sum_le
  intro b hb
  split_ifs
  · rw [map_mul]
    exact mul_le_mul' (coefficient_value_le_gauss v p a) (coefficient_value_le_gauss v q b)
  · simp

/-- All alternative splits of the selected concatenation have strictly
smaller valuation than the selected product coefficient. -/
theorem gauss_product_other_split_lt (v : Valuation F Γ₀)
    (p q : FreeAlgebra F (Fin k)) (u w : List (Fin k))
    (hu : v (freeCoefficients p u)=gaussValue v p)
    (hw : v (freeCoefficients q w)=gaussValue v q)
    (hplen : ∀a,v (freeCoefficients p a)=gaussValue v p → a.length≤u.length)
    (hqlen : ∀b,v (freeCoefficients q b)=gaussValue v q → b.length≤w.length)
    (hp : gaussValue v p≠0) (hq : gaussValue v q≠0)
    (a b : List (Fin k)) (hne : (a,b)≠(u,w)) :
    v (if a++b=u++w then freeCoefficients p a*freeCoefficients q b else 0)<
      gaussValue v p*gaussValue v q := by
  classical
  split_ifs with he
  · rw [map_mul]
    have ha := coefficient_value_le_gauss v p a
    have hb := coefficient_value_le_gauss v q b
    apply lt_of_le_of_ne (mul_le_mul' ha hb)
    intro hmul
    have hea : v (freeCoefficients p a)=gaussValue v p := by
      by_contra h
      have hlt := mul_lt_mul_of_pos_right (lt_of_le_of_ne ha h) (zero_lt_iff.mpr hq)
      have hle := mul_le_mul_left' hb (v (freeCoefficients p a))
      exact (ne_of_lt (hle.trans_lt hlt)) hmul
    have heb : v (freeCoefficients q b)=gaussValue v q := by
      rw [hea] at hmul
      exact mul_left_cancel₀ hp hmul
    have haL := hplen a hea
    have hbL := hqlen b heb
    have heL := congrArg List.length he
    simp only [List.length_append] at heL
    have haeq : a=u := List.append_inj_left he (by omega)
    have hbeq : b=w := by simpa only [haeq,List.append_cancel_left_eq] using he
    exact hne (Prod.ext haeq hbeq)
  · simpa only [map_zero] using (zero_lt_iff.mpr (mul_ne_zero hp hq))

/-- Exact multiplicativity of the coefficient Gauss valuation on the free
algebra, over an arbitrary valued coefficient field. -/
theorem gaussValue_mul (v : Valuation F Γ₀) (p q : FreeAlgebra F (Fin k)) :
    gaussValue v (p*q)=gaussValue v p*gaussValue v q := by
  classical
  by_cases hp : p=0
  · simp [hp]
  by_cases hq : q=0
  · simp [hq]
  obtain ⟨u,hu0,hu,hulen⟩ := exists_gauss_word v p hp
  obtain ⟨w,hw0,hw,hwlen⟩ := exists_gauss_word v q hq
  have hcoef : v (freeCoefficients (p*q) (u++w))=gaussValue v p*gaussValue v q := by
    rw [freeCoefficients_mul]
    have hmem : (u,w)∈(freeCoefficients p).support×ˢ(freeCoefficients q).support :=
      Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr hu0,Finsupp.mem_support_iff.mpr hw0⟩
    have hdom := v.map_sum_eq_of_lt hmem
      (f:=fun ab : List (Fin k) × List (Fin k)=>
        if ab.1++ab.2=u++w then freeCoefficients p ab.1*freeCoefficients q ab.2 else 0)
      (by simp only [if_pos rfl,if_true,map_mul,hu,hw]; exact mul_ne_zero (gaussValue_ne_zero v p hp) (gaussValue_ne_zero v q hq))
      (by
        intro ab hab
        have hne : ab≠(u,w) := by
          intro he
          subst ab
          simp at hab
        simpa only [if_pos rfl,if_true,map_mul,hu,hw] using gauss_product_other_split_lt v p q u w
          hu hw hulen hwlen (gaussValue_ne_zero v p hp) (gaussValue_ne_zero v q hq) ab.1 ab.2 hne)
    simpa only [Finset.sum_product,if_pos rfl,if_true,map_mul,hu,hw] using hdom
  exact le_antisymm (gaussValue_mul_le v p q)
    (hcoef.symm.trans_le (coefficient_value_le_gauss v (p*q) (u++w)))

/-- A coefficientwise bound is exactly a bound on the coefficient maximum. -/
theorem gaussValue_le_of_coefficients (v : Valuation F Γ₀)
    (p : FreeAlgebra F (Fin k)) (C : Γ₀)
    (h : ∀w : List (Fin k),v (freeCoefficients p w)≤C) : gaussValue v p≤C := by
  apply Finset.sup_le
  intro w hw
  exact h w

/-- An actual nonzero polynomial intertwiner forces equal coefficient Gauss
valuations. No stable-association or invertible-matrix hypothesis is needed. -/
theorem gaussValue_eq_of_intertwine (v : Valuation F Γ₀)
    (p q a : FreeAlgebra F (Fin k)) (ha : a≠0) (h : p*a=a*q) :
    gaussValue v p=gaussValue v q := by
  have he := congrArg (gaussValue v) h
  rw [gaussValue_mul,gaussValue_mul,mul_comm (gaussValue v a)] at he
  exact mul_right_cancel₀ (gaussValue_ne_zero v a ha) he

/-- Coefficient integrality for the source passes to the target through the
literal polynomial intertwiner. -/
theorem coefficient_value_le_of_intertwine (v : Valuation F Γ₀)
    (p q a : FreeAlgebra F (Fin k)) (ha : a≠0) (h : p*a=a*q)
    (C : Γ₀) (hp : ∀w : List (Fin k),v (freeCoefficients p w)≤C)
    (w : List (Fin k)) : v (freeCoefficients q w)≤C := by
  apply (coefficient_value_le_gauss v q w).trans
  rw [←gaussValue_eq_of_intertwine v p q a ha h]
  exact gaussValue_le_of_coefficients v p C hp

end PolynomialWigner.FreeField
