import PolynomialWigner.FreeFieldSyzygy

/-! A finite commuting family in a free algebra generates a principal left
ideal. This is derived from the actual two-generator Bézout algorithm, with
the common left multiples constructed from the commuting generators. -/
noncomputable section
namespace PolynomialWigner.FreeField
variable {F : Type*} [Field F] {k : ℕ}

theorem freeLeftSpan_mul_mem (B : Set (FreeAlgebra F (Fin k))) (a : FreeAlgebra F (Fin k))
    (ha : ∀b∈B,b*a=a*b) (x : FreeAlgebra F (Fin k))
    (hx : x∈Submodule.span (FreeAlgebra F (Fin k)) B) :
    x*a∈Submodule.span (FreeAlgebra F (Fin k)) B := by
  induction hx using Submodule.span_induction with
  | mem b hb =>
    rw [ha b hb]
    exact Submodule.smul_mem _ a (Submodule.subset_span hb)
  | zero => simpa using (Submodule.zero_mem (Submodule.span (FreeAlgebra F (Fin k)) B))
  | add x y hx hy ihx ihy => simpa only [add_mul] using Submodule.add_mem _ ihx ihy
  | smul r x hx ih =>
    change (r*x)*a∈_
    rw [mul_assoc]
    exact Submodule.smul_mem _ r ih

theorem finite_commuting_left_span_principal (B : Finset (FreeAlgebra F (Fin k)))
    (hcomm : ∀a∈B,∀b∈B,a*b=b*a) :
    ∃e : FreeAlgebra F (Fin k),
      Submodule.span (FreeAlgebra F (Fin k)) (B:Set (FreeAlgebra F (Fin k)))=
        Submodule.span (FreeAlgebra F (Fin k)) {e} := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨0,by rw [Finset.coe_empty,Submodule.span_empty,Submodule.span_singleton_eq_bot.mpr rfl]⟩
  | @insert a B ha ih =>
    obtain ⟨e,he⟩ := ih (fun x hx y hy=>hcomm x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    by_cases haz : a=0
    · subst a
      exact ⟨e,by simpa only [Finset.coe_insert,Submodule.span_insert_zero] using he⟩
    by_cases hez : e=0
    · refine ⟨a,?_⟩
      rw [Finset.coe_insert,Submodule.span_insert,he,hez]
      rw [Submodule.span_singleton_eq_bot.mpr rfl,sup_bot_eq]
    have heB : e∈Submodule.span (FreeAlgebra F (Fin k)) (B:Set (FreeAlgebra F (Fin k))) := by
      rw [he]
      exact Submodule.mem_span_singleton_self e
    have hea := freeLeftSpan_mul_mem (B:Set (FreeAlgebra F (Fin k))) a
      (fun b hb=>hcomm b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _)) e heB
    rw [he,Submodule.mem_span_singleton] at hea
    obtain ⟨q,hq⟩ := hea
    change q*e=e*a at hq
    have hqz : q≠0 := by
      intro hz
      apply mul_ne_zero hez haz
      rw [←hq,hz,zero_mul]
    obtain ⟨d,u,v,a',e',hd,hd',ha',he'⟩ := freePolynomial_left_bezout a e e q haz hez hez hqz hq.symm
    refine ⟨d,le_antisymm ?_ ?_⟩
    · have hB : Submodule.span (FreeAlgebra F (Fin k)) (B:Set (FreeAlgebra F (Fin k)))≤
          Submodule.span (FreeAlgebra F (Fin k)) {d} := by
        rw [he]
        apply Submodule.span_le.mpr
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact Submodule.mem_span_singleton.mpr ⟨e',he'.symm⟩
      apply Submodule.span_le.mpr
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Submodule.mem_span_singleton.mpr ⟨a',ha'.symm⟩
      · exact hB (Submodule.subset_span hx)
    · apply Submodule.span_le.mpr
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      rw [hd']
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ u (Submodule.subset_span (Finset.mem_insert_self _ _))
      · apply Submodule.smul_mem _ v
        exact (Submodule.span_mono (by intro x hx; exact Finset.mem_insert_of_mem hx)) heB

end PolynomialWigner.FreeField
