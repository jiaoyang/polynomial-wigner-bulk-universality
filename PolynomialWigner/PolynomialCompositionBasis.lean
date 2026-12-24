import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! The residue-power decomposition of K[X] over K[p]. Every nonconstant
polynomial p gives an actual basis sequence, from which the finite
polynomial-coefficient expansion is constructed. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open Polynomial
variable {K : Type*} [Field K]

def compositionPowerSequence (p : Polynomial K) (hp : 0 < p.natDegree) :
    Polynomial.Sequence K where
  elems' n := p^(n/p.natDegree)*X^(n%p.natDegree)
  degree_eq' n := by
    have hp0 : p ≠ 0 := by intro h; simp [h] at hp
    rw [degree_mul,degree_pow,degree_pow,degree_X,degree_eq_natDegree hp0]
    have h' : n/p.natDegree*p.natDegree+n%p.natDegree=n := by
      rw [Nat.mul_comm (n/p.natDegree) p.natDegree]
      exact Nat.div_add_mod n p.natDegree
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_one,nsmul_eq_mul] using
      congrArg (fun m : ℕ => (m : WithBot ℕ)) h'

theorem compositionPowerSequence_span (p : Polynomial K) (hp : 0 < p.natDegree) :
    Submodule.span K (Set.range (fun a : Fin p.natDegree × ℕ => p^a.2*X^a.1.val)) = ⊤ := by
  have hs := (compositionPowerSequence p hp).span
    (fun n => isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr
      ((compositionPowerSequence p hp).ne_zero n)))
  apply top_unique
  rw [←hs]
  apply Submodule.span_mono
  rintro _ ⟨n,rfl⟩
  exact ⟨(⟨n%p.natDegree,Nat.mod_lt n hp⟩,n/p.natDegree),rfl⟩

/-- Every polynomial has a finite expansion in the powers below deg p,
with coefficients that are polynomials in p itself. -/
theorem polynomial_composition_expansion (p : Polynomial K) (hp : 0 < p.natDegree)
    (q : Polynomial K) :
    ∃ a : Fin p.natDegree → Polynomial K,
      q = ∑ i, (a i).comp p * X^i.val := by
  classical
  have hq : q ∈ Submodule.span K
      (Set.range (fun a : Fin p.natDegree × ℕ => p^a.2*X^a.1.val)) := by
    rw [compositionPowerSequence_span p hp]
    trivial
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i,n⟩,rfl⟩ := hx
    refine ⟨fun j => if j=i then X^n else 0,?_⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a,ha⟩ := ihx
    obtain ⟨b,hb⟩ := ihy
    refine ⟨fun i => a i+b i,?_⟩
    rw [ha,hb]
    simp only [add_comp,add_mul,Finset.sum_add_distrib]
  | smul c x hx ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun i => C c*a i,?_⟩
    rw [ha,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_assoc,smul_eq_C_mul]

/-- Distinct residue powers cannot cancel, even with polynomial coefficients
in p. This is the independence part of the decomposition. -/
theorem polynomial_composition_sum_eq_zero (p : Polynomial K) (hp : 0 < p.natDegree)
    (a : Fin p.natDegree → Polynomial K)
    (ha : (∑ i, (a i).comp p * X^i.val) = 0) : ∀ i, a i = 0 := by
  classical
  let f := fun i : Fin p.natDegree => (a i).comp p * X^i.val
  have hd : Set.Pairwise {i | i ∈ (Finset.univ : Finset (Fin p.natDegree)) ∧ f i ≠ 0}
      (fun i j => (f i).degree ≠ (f j).degree) := by
    intro i hi j hj hij he
    have hi0 : (a i).comp p ≠ 0 := left_ne_zero_of_mul (show f i ≠ 0 from hi.2)
    have hj0 : (a j).comp p ≠ 0 := left_ne_zero_of_mul (show f j ≠ 0 from hj.2)
    have hn := natDegree_eq_of_degree_eq he
    dsimp only [f] at hn
    rw [natDegree_mul_X_pow i.val hi0,natDegree_mul_X_pow j.val hj0,natDegree_comp,natDegree_comp] at hn
    have hm := congrArg (fun n => n % p.natDegree) hn
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,mul_zero,Nat.zero_mod,zero_add,
      Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hm
    exact hij (Fin.ext hm)
  have hs := degree_sum_eq_of_disjoint f Finset.univ hd
  have hz : (∑ i, f i) = 0 := ha
  rw [hz,degree_zero] at hs
  intro i
  have hi : (f i).degree ≤ ⊥ := by
    rw [hs]
    exact Finset.le_sup (f := fun j => (f j).degree) (Finset.mem_univ i)
  have hfi : f i = 0 := degree_eq_bot.mp (le_antisymm hi bot_le)
  have hcomp : (a i).comp p = 0 :=
    (mul_eq_zero.mp hfi).resolve_right (pow_ne_zero _ X_ne_zero)
  rcases comp_eq_zero_iff.mp hcomp with h|⟨_,hc⟩
  · exact h
  · have := congrArg natDegree hc
    simp only [natDegree_C] at this
    omega

theorem polynomial_composition_expansion_unique (p : Polynomial K) (hp : 0 < p.natDegree)
    (q : Polynomial K) :
    ∃! a : Fin p.natDegree → Polynomial K,
      q = ∑ i, (a i).comp p * X^i.val := by
  obtain ⟨a,ha⟩ := polynomial_composition_expansion p hp q
  refine ⟨a,ha,?_⟩
  intro b hb
  have hz : (∑ i, (b i-a i).comp p*X^i.val) = 0 := by
    simp only [sub_comp,sub_mul,Finset.sum_sub_distrib,←ha,←hb,sub_self]
  have h := polynomial_composition_sum_eq_zero p hp _ hz
  funext i
  exact sub_eq_zero.mp (h i)

/-- A polynomial that is rational in p is already polynomial in p. This
intersection statement keeps both numerator and denominator explicit. -/
theorem polynomial_of_rational_composition (p : Polynomial K) (hp : 0 < p.natDegree)
    (q a b : Polynomial K) (hb : b ≠ 0) (he : b.comp p*q=a.comp p) :
    ∃ c : Polynomial K, q=c.comp p := by
  classical
  obtain ⟨c,hc⟩ := polynomial_composition_expansion p hp q
  let z : Fin p.natDegree := ⟨0,hp⟩
  have ha : a.comp p = ∑ i : Fin p.natDegree,
      (if i=z then a else 0).comp p*X^i.val := by
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro i hi hiz
      simp [hiz]
    · intro hz
      exact (hz (Finset.mem_univ z)).elim
  have hz : (∑ i : Fin p.natDegree,
      (b*c i-(if i=z then a else 0)).comp p*X^i.val) = 0 := by
    simp only [sub_comp,mul_comp,sub_mul,Finset.sum_sub_distrib]
    have hmul : (∑ i, b.comp p*(c i).comp p*X^i.val) = b.comp p*q := by
      rw [hc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hmul,←ha,he,sub_self]
  have hzero := polynomial_composition_sum_eq_zero p hp _ hz
  have hci (i : Fin p.natDegree) (hi : i ≠ z) : c i=0 := by
    have h := hzero i
    simp only [if_neg hi,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hb
  refine ⟨c z,?_⟩
  rw [hc,Finset.sum_eq_single z]
  · simp [z]
  · intro i hi hiz
    simp [hci i hiz]
  · intro hz
    exact (hz (Finset.mem_univ z)).elim

end PolynomialWigner
