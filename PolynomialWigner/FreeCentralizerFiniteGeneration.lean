import PolynomialWigner.FreeCentralizerDependence
import Mathlib.Data.Nat.ModEq

/-! Actual finite generation of a centralizer over the powers of its defining
polynomial. Representatives are chosen at the least degree in each occurring
residue class modulo the defining degree, and every element is reduced by
leading-degree cancellation. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ}
set_option maxHeartbeats 800000

/-- The entire centralizer is spanned by powers of p times at most deg p
actual centralizing polynomials, chosen before the element to be expanded. -/
theorem centralizer_power_generators (p : NCPolynomial k) (hp : Nonconstant p) :
    ∃b : Fin (freeDegree p)→NCPolynomial k,
      (∀r,p*b r=b r*p) ∧
      ∀q : NCPolynomial k,p*q=q*p →
        q∈Submodule.span ℂ (Set.range (fun a : Fin (freeDegree p)×ℕ =>p^a.2*b a.1)) := by
  classical
  let d := freeDegree p
  have hd : 0<d := (nonconstant_iff_freeDegree_pos p).mp hp
  let Good (r : Fin d) (q : NCPolynomial k) : Prop :=
    q≠0 ∧ p*q=q*p ∧ freeDegree q%d=r.val
  have hchoose (r : Fin d) : ∃b : NCPolynomial k,p*b=b*p ∧
      ∀q,Good r q → b≠0 ∧ freeDegree b≤freeDegree q ∧ freeDegree b%d=r.val := by
    by_cases he : ∃q,Good r q
    · have hen : ∃n,∃q,Good r q ∧ freeDegree q=n := by
        obtain ⟨q,hq⟩ := he
        exact ⟨freeDegree q,q,hq,rfl⟩
      obtain ⟨b,hb,hbd⟩ := Nat.find_spec hen
      refine ⟨b,hb.2.1,?_⟩
      intro q hq
      refine ⟨hb.1,?_,hb.2.2⟩
      rw [hbd]
      exact Nat.find_min' hen ⟨q,hq,rfl⟩
    · exact ⟨0,by simp,fun q hq =>(he ⟨q,hq⟩).elim⟩
  choose b hbc hmin using hchoose
  refine ⟨b,hbc,?_⟩
  have hspan : ∀n : ℕ,∀q : NCPolynomial k,freeDegree q=n → p*q=q*p →
      q∈Submodule.span ℂ (Set.range (fun a : Fin d×ℕ =>p^a.2*b a.1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hqn hcomm
      by_cases hq : q=0
      · rw [hq]
        exact Submodule.zero_mem _
      let r : Fin d := ⟨freeDegree q%d,Nat.mod_lt _ hd⟩
      have hgood : Good r q := ⟨hq,hcomm,rfl⟩
      obtain ⟨hb0,hbdeg,hbmod⟩ := hmin r q hgood
      have hmod : Nat.ModEq d (freeDegree (b r)) (freeDegree q) := hbmod
      obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hbdeg).mp hmod
      have htd : t*d+freeDegree (b r)=freeDegree q := by
        rw [Nat.mul_comm t d,←ht,Nat.sub_add_cancel hbdeg]
      let g : NCPolynomial k := p^t*b r
      have hg0 : g≠0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hb0
      have hgdeg : freeDegree g=freeDegree q := by
        dsimp [g]
        rw [freeDegree_mul _ _ (pow_ne_zero _ hp.ne_zero) hb0,freeDegree_pow _ hp.ne_zero]
        exact htd
      have hgcomm : p*g=g*p :=
        ((Commute.refl p).pow_right t).mul_right (show Commute p (b r) from hbc r) |>.eq
      have hgmem : g∈Submodule.span ℂ (Set.range (fun a : Fin d×ℕ =>p^a.2*b a.1)) :=
        Submodule.subset_span ⟨(r,t),rfl⟩
      obtain ⟨z,hz,hc,he|hsmall⟩ := centralizer_cancel_top_degree p q g hp hq hg0
        hcomm hgcomm hgdeg.symm
      · rw [sub_eq_zero.mp he]
        exact Submodule.smul_mem _ z hgmem
      · have hm := ih (freeDegree (q-z•g)) (by omega) (q-z•g) rfl hc
        have hzmem := Submodule.smul_mem _ z hgmem
        simpa only [sub_add_cancel] using Submodule.add_mem _ hm hzmem
  intro q hq
  exact hspan _ q rfl hq

/-- Explicit finite generation over the univariate ring ℂ[p]. In particular,
the generators and their number are fixed before the commuting polynomial q. -/
theorem centralizer_polynomial_generators (p : NCPolynomial k) (hp : Nonconstant p) :
    ∃b : Fin (freeDegree p)→NCPolynomial k,
      (∀r,p*b r=b r*p) ∧
      ∀q : NCPolynomial k,p*q=q*p →
        ∃a : Fin (freeDegree p)→Polynomial ℂ,
          q=∑r,Polynomial.aeval p (a r)*b r := by
  classical
  obtain ⟨b,hb,hspan⟩ := centralizer_power_generators p hp
  refine ⟨b,hb,?_⟩
  intro q hq
  have hm := hspan q hq
  clear hq
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨r,n⟩,rfl⟩ := hx
    refine ⟨fun s=>if s=r then Polynomial.X^n else 0,?_⟩
    simp [apply_ite,Polynomial.aeval_X_pow]
  | zero => exact ⟨fun _=>0,by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a,ha⟩ := ihx
    obtain ⟨c,hc⟩ := ihy
    refine ⟨fun r=>a r+c r,?_⟩
    rw [ha,hc]
    simp only [map_add,add_mul,Finset.sum_add_distrib]
  | smul z x hx ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun r=>z•a r,?_⟩
    rw [ha,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [map_smul,smul_mul_assoc]

end PolynomialWigner
