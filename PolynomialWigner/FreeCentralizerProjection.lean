import PolynomialWigner.FreePeriodicProjection

/-! An actual nonconstant polynomial-valued homomorphism on the centralizer,
constructed using its proved finite generation and a maximal periodic word. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ}
set_option maxHeartbeats 800000

lemma Nonconstant.variables_pos {p : NCPolynomial k} (hp : Nonconstant p) : 0<k := by
  obtain ⟨w,hw,hdeg⟩ := exists_top_word p hp.ne_zero
  have hn := (nonconstant_iff_freeDegree_pos p).mp hp
  cases w with
  | nil => simp at hdeg; omega
  | cons r w => exact Nat.zero_lt_of_lt r.isLt

/-- Every finite family containing a nonconstant polynomial fits in a
periodic-word subalgebra on which at least one of its images is nonconstant. -/
theorem finite_family_periodic_projection (B : Finset (NCPolynomial k))
    (hnc : ∃p∈B,Nonconstant p) :
    ∃hk : 0<k,∃t : ℝ,(∀p∈B,freePeriodicSupported t p) ∧
      ∃p∈B,∀z : ℂ,freePeriodicProjection t p≠Polynomial.C z := by
  classical
  obtain ⟨p,hpB,hp⟩ := hnc
  have hk := hp.variables_pos
  let W := B.biUnion (fun q=>(freeCoefficients q).support.erase [])
  have hW : W.Nonempty := by
    obtain ⟨w,hw,hd⟩ := exists_top_word p hp.ne_zero
    have hw0 : w≠[] := by
      intro he
      rw [he,List.length_nil] at hd
      exact ((nonconstant_iff_freeDegree_pos p).mp hp).ne' hd.symm
    refine ⟨w,Finset.mem_biUnion.mpr ⟨p,hpB,?_⟩⟩
    exact Finset.mem_erase.mpr ⟨hw0,Finsupp.mem_support_iff.mpr hw⟩
  obtain ⟨w,hw,hmax⟩ := W.exists_max_image freePeriodicWeight hW
  obtain ⟨q,hqB,hqw⟩ := Finset.mem_biUnion.mp hw
  have hw0 := (Finset.mem_erase.mp hqw).1
  have hc := Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hqw).2
  refine ⟨hk,freePeriodicWeight w,?_,q,hqB,freePeriodicProjection_nonconstant hk q w hw0 hc⟩
  intro a ha u hu
  by_cases hu0 : u=[]
  · exact Or.inl hu0
  · exact Or.inr (hmax u (Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_erase.mpr ⟨hu0,Finsupp.mem_support_iff.mpr hu⟩⟩))

lemma aeval_mem_subalgebra (S : Subalgebra ℂ (NCPolynomial k))
    (p : NCPolynomial k) (hp : p∈S) (a : Polynomial ℂ) : Polynomial.aeval p a∈S := by
  rw [Polynomial.aeval_eq_sum_range]
  apply S.sum_mem
  intro i hi
  exact S.toSubmodule.smul_mem _ (S.pow_mem hp i)

def freeCentralizer (p : NCPolynomial k) : Subalgebra ℂ (NCPolynomial k) :=
  Subalgebra.centralizer ℂ {p}

lemma mem_freeCentralizer (p q : NCPolynomial k) : q∈freeCentralizer p ↔ p*q=q*p := by
  simp [freeCentralizer,Subalgebra.mem_centralizer_iff]

/-- A fully constructed nonconstant homomorphism from the actual centralizer
of any nonconstant free polynomial into the ordinary polynomial ring. -/
theorem centralizer_exists_polynomial_hom (p : NCPolynomial k) (hp : Nonconstant p) :
    ∃F : freeCentralizer p →ₐ[ℂ] Polynomial ℂ,
      ∃q : freeCentralizer p,∀z : ℂ,F q≠Polynomial.C z := by
  classical
  obtain ⟨b,hb,hexpand⟩ := centralizer_polynomial_generators p hp
  let B : Finset (NCPolynomial k) := insert p (Finset.univ.image b)
  obtain ⟨hk,t,hB,q,hqB,hqnonconstant⟩ := finite_family_periodic_projection B ⟨p,by simp [B],hp⟩
  have hpS : p∈freePeriodicSubalgebra hk t := hB p (by simp [B])
  have hbS (r : Fin (freeDegree p)) : b r∈freePeriodicSubalgebra hk t :=
    hB (b r) (by simp [B])
  have hinc : freeCentralizer p≤freePeriodicSubalgebra hk t := by
    intro a ha
    obtain ⟨c,hc⟩ := hexpand a ((mem_freeCentralizer p a).mp ha)
    rw [hc]
    apply (freePeriodicSubalgebra hk t).sum_mem
    intro r hr
    exact (freePeriodicSubalgebra hk t).mul_mem
      (aeval_mem_subalgebra _ p hpS (c r)) (hbS r)
  have hqC : q∈freeCentralizer p := by
    apply (mem_freeCentralizer p q).mpr
    rcases Finset.mem_insert.mp hqB with rfl|hqB
    · rfl
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hqB
      exact hb r
  refine ⟨(freePeriodicProjectionHom hk t).comp (Subalgebra.inclusion hinc),⟨q,hqC⟩,?_⟩
  exact hqnonconstant

end PolynomialWigner
