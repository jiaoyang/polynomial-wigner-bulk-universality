import PolynomialWigner.HigherCumulants
import PolynomialWigner.JetMonomialAllocation

/-! The one-factor and many-factor cumulant estimates for arbitrary finite derivative lists. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {α : Type*} [Fintype α]

/-- Every nonempty list of differentiated trace factors has the same
`N⁻²η⁻³` scale. Its exact total derivative allocation pays for every loss
of the initial square-sum improvement. -/
theorem differentiated_list_cumulant_bound (κ Φ : α → ℂ)
    (l : List (ℕ × (α → ℂ))) (a ℓ : ℕ) (n η Z C : ℝ)
    (hn : 1 ≤ n) (hη : 0 < η) (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (hweak : 1 ≤ n^3*η^2) (hℓ : 2 ≤ ℓ) (hne : l ≠ [])
    (hpositive : ∀ t ∈ l, 1 ≤ t.1) (halloc : a+(l.map Prod.fst).sum = ℓ)
    (hκ : ∀ i, ‖κ i‖ ≤ C/n^(ℓ+1))
    (hΦ : (∑ i, ‖Φ i‖^2) ≤ (C*Real.sqrt Z/η*initialSquareGain n (a=0))^2)
    (hΦmax : ∀ i, ‖Φ i‖ ≤ C/(n^2*η))
    (hTsq : ∀ t ∈ l, (∑ i, ‖t.2 i‖^2) ≤ (C*Real.sqrt Z/η^2*initialSquareGain n (t.1=1))^2)
    (hTmax : ∀ t ∈ l, ∀ i, ‖t.2 i‖ ≤ C/(n^2*η^2)) :
    ‖∑ i, κ i*Φ i*(l.map (fun t => t.2 i)).prod‖ ≤ C^(l.length+2)*Z/(n^4*η^3) := by
  rcases l with _ | ⟨⟨m,f⟩,l⟩
  · exact False.elim (hne rfl)
  rcases l with _ | ⟨⟨m',g⟩,r⟩
  · have hh := one_factor_cumulant_cut_bound κ Φ f n η Z C C C hn hη hZ hC hC hC
      a m ℓ (hpositive (m,f) List.mem_cons_self) hℓ (by simpa using halloc) hκ hΦ
      (hTsq (m,f) List.mem_cons_self)
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.length_cons,List.length_nil,show (0+1)+2=3 by rfl,pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using hh
  · have hrest : ∀ t ∈ r, 1 ≤ t.1 := fun t ht => hpositive t (by simp only [List.mem_cons]; exact Or.inr (Or.inr ht))
    have hbound : ∀ s : List (ℕ × (α → ℂ)), (∀ t ∈ s, 1 ≤ t.1) → s.length ≤ (s.map Prod.fst).sum := by
      intro s hs
      induction s with
      | nil => exact le_rfl
      | cons t s ih =>
        have ht := hs t List.mem_cons_self
        have hr := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
        simp only [List.length_cons,List.map_cons,List.sum_cons]
        omega
    have hrlen := hbound r hrest
    have hh := many_factor_cumulant_cut_bound r.length κ Φ f g (fun j : Fin r.length => r[j].2)
      n η Z C C C hn hη hZ hC hC hC hweak m m' ℓ
      (hpositive (m,f) List.mem_cons_self)
      (hpositive (m',g) (List.mem_cons_of_mem _ List.mem_cons_self))
      (by simp only [List.map_cons,List.sum_cons] at halloc; omega) hκ hΦmax
      (hTsq (m,f) List.mem_cons_self)
      (hTsq (m',g) (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun j i => hTmax r[j] (by simp only [List.mem_cons]; exact Or.inr (Or.inr (List.getElem_mem j.isLt))) i)
    have he (i : α) : (∏ j : Fin r.length, r[j].2 i) = (r.map (fun t => t.2 i)).prod :=
      Fin.prod_univ_fun_getElem r (fun t => t.2 i)
    simp only [he] at hh
    calc
      _ = ‖∑ i, κ i*Φ i*f i*g i*(r.map (fun t => t.2 i)).prod‖ := by
        simp only [List.map_cons,List.prod_cons,mul_assoc]
      _ ≤ C*C*C^(r.length+2)*Z/(n^4*η^3) := hh
      _ = _ := by
        simp only [List.length_cons]
        rw [show C*C*C^(r.length+2) = C^(r.length+4) by
          calc
            _ = C^2*C^(r.length+2) := by ring
            _ = _ := by rw [← pow_add]; congr 1; omega]

end PolynomialWigner
