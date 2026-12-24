import PolynomialWigner.FreeCentralizerLeadingWord
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The centralizer of a nonconstant free polynomial has linear growth: its
part of degree at most n is spanned by at most n+1 actual polynomials. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}
set_option maxHeartbeats 800000

/-- An explicit finite-dimensional bound, constructed one degree at a time
using the proved leading-word cancellation lemma. -/
theorem centralizer_degree_finite_span (p : NCPolynomial k) (hp : Nonconstant p) (n : ℕ) :
    ∃B : Finset (NCPolynomial k),B.card≤n+1 ∧
      (∀b∈B,p*b=b*p ∧ freeDegree b≤n) ∧
      ∀q : NCPolynomial k,p*q=q*p → freeDegree q≤n →
        q∈Submodule.span ℂ (B:Set (NCPolynomial k)) := by
  classical
  induction n with
  | zero =>
    refine ⟨{1},by simp,?_,?_⟩
    · intro b hb
      simp only [Finset.mem_singleton] at hb
      subst b
      simp
    · intro q hcomm hq
      obtain ⟨z,hz⟩ := (freeDegree_eq_zero_iff q).mp (Nat.eq_zero_of_le_zero hq)
      rw [hz]
      have h1 : (1:NCPolynomial k)∈Submodule.span ℂ (↑({1}:Finset (NCPolynomial k))) :=
        Submodule.subset_span (by simp)
      simpa only [Algebra.smul_def,mul_one] using Submodule.smul_mem _ z h1
  | succ n ih =>
    obtain ⟨B,hcard,hB,hspan⟩ := ih
    by_cases hex : ∃q : NCPolynomial k,p*q=q*p ∧ freeDegree q=n+1
    · obtain ⟨q,hcomm,hdeg⟩ := hex
      have hq : q≠0 := by intro h; simp [h] at hdeg
      refine ⟨insert q B,?_,?_,?_⟩
      · exact (Finset.card_insert_le q B).trans (by omega)
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact ⟨hcomm,by omega⟩
        · exact ⟨(hB b hb).1,(hB b hb).2.trans (by omega)⟩
      · intro r hr hrd
        have hmono : Submodule.span ℂ (B:Set (NCPolynomial k))≤
            Submodule.span ℂ ((insert q B : Finset (NCPolynomial k)):Set (NCPolynomial k)) :=
          Submodule.span_mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
        by_cases hrl : freeDegree r≤n
        · exact hmono (hspan r hr hrl)
        have hreq : freeDegree r=freeDegree q := by omega
        have hr0 : r≠0 := by intro h; simp [h] at hrl
        obtain ⟨z,hz,hc,he|hd⟩ := centralizer_cancel_top_degree p r q hp hr0 hq hr hcomm hreq
        · have heq : r=z•q := sub_eq_zero.mp he
          rw [heq]
          exact Submodule.smul_mem _ z (Submodule.subset_span (by simp))
        · have hsmall : r-z•q∈Submodule.span ℂ ((insert q B : Finset (NCPolynomial k)):Set (NCPolynomial k)) :=
            hmono (hspan _ hc (by omega))
          have htop : z•q∈Submodule.span ℂ ((insert q B : Finset (NCPolynomial k)):Set (NCPolynomial k)) :=
            Submodule.smul_mem _ z (Submodule.subset_span (by simp))
          simpa only [sub_add_cancel] using Submodule.add_mem _ hsmall htop
    · refine ⟨B,by omega,?_,?_⟩
      · intro b hb
        exact ⟨(hB b hb).1,(hB b hb).2.trans (by omega)⟩
      · intro q hcomm hq
        have hsmall : freeDegree q≤n := by
          by_contra hh
          apply hex
          exact ⟨q,hcomm,by omega⟩
        exact hspan q hcomm hsmall

end PolynomialWigner
