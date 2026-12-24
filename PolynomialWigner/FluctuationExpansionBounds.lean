import PolynomialWigner.FluctuationWordStructure

/-! Quantitative bounds for the proved finite singleton expansion. The
moment hypotheses bound ordinary expanded products at their off-diagonal
degree; the additional singleton powers are proved by the expansion. -/
noncomputable section
namespace PolynomialWigner.FluctuationWord
variable {ι : Type*} [DecidableEq ι]

theorem norm_sum_list_map_bound {α : Type*} (l : List α) (F : α → ℂ) (B : ℝ)
    (hF : ∀a∈l,‖F a‖≤B) : ‖(l.map F).sum‖≤(l.length:ℝ)*B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ‖F a‖+‖(l.map F).sum‖ := norm_add_le _ _
      _ ≤ B+(l.length:ℝ)*B := add_le_add (hF a (by simp))
        (ih (fun b hb=>hF b (List.mem_cons_of_mem _ hb)))
      _ = _ := by ring

theorem norm_iterated_sum_le (E : List (Factor ι) → ℂ) (as : List ι)
    (fs : List (Factor ι)) (L : ℕ) (hL : bundleLength fs+4*as.length≤L)
    (ψ C : ℝ) (hψ : 0≤ψ) (hψ₁ : ψ≤1) (hC : 0≤C)
    (hb : ∀t∈iterateCorrections as fs,‖E t.2‖≤C*ψ^(bundleDegree t.2)) :
    ‖((iterateCorrections as fs).map (fun t=>(t.1:ℂ)*E t.2)).sum‖≤
      (L:ℝ)^as.length*C*ψ^(bundleDegree fs+as.length) := by
  have hcount : ((iterateCorrections as fs).length:ℝ)≤(L:ℝ)^as.length := by
    exact_mod_cast iterateCorrections_count as fs L hL
  calc
    _ ≤ ((iterateCorrections as fs).length:ℝ)*(C*ψ^(bundleDegree fs+as.length)) := by
      apply norm_sum_list_map_bound
      intro t ht
      have hsg : ‖(t.1:ℂ)‖=1 := by
        rcases iterateCorrections_sign as fs t ht with h|h <;> simp [h]
      rw [norm_mul,hsg,one_mul]
      apply (hb t ht).trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hψ hψ₁ (iterateCorrections_degree as fs t ht)) hC
    _ ≤ (L:ℝ)^as.length*(C*ψ^(bundleDegree fs+as.length)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring

/-- A length-`n` inverse-diagonal moment gains one small factor for every
singleton root. The constant is independent of the physical dimension. -/
theorem norm_initial_expectation_singleton_gain (E : List (Factor ι) → ℂ)
    (hstep : ∀(U : Finset ι) fs a, SupportedBundle U fs → a∉U →
      (fs.map Factor.root).count a=1 →
      E fs=((bundleCorrections a fs).map (fun t=>(t.1:ℂ)*E t.2)).sum)
    {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool)
    (ψ C : ℝ) (hψ : 0≤ψ) (hψ₁ : ψ≤1) (hC : 0≤C)
    (hb : ∀(U : Finset ι) gs,U.card≤n → SupportedBundle U gs → PrimitiveBundle gs →
      gs.map Factor.root=(initialBundle f ε).map Factor.root → bundleLength gs≤5*n →
      ‖E gs‖≤C*ψ^(bundleDegree gs)) :
    ‖E (initialBundle f ε)‖≤(5*n+1:ℝ)^n*C*ψ^(n+(singletonLabels f).card) := by
  let as := (singletonLabels f).toList
  have hlen : as.length=(singletonLabels f).card := by simp [as]
  have has : as.Nodup := Finset.nodup_toList _
  have hle : as.length≤n := by rw [hlen]; exact singletonLabels_card_le f
  have hlone : ∀a∈as,((initialBundle f ε).map Factor.root).count a=1 := by
    intro a ha
    rw [initialBundle_root_count]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
  have hid := expectation_iterateCorrections E hstep ∅ as (initialBundle f ε)
    (initialBundle_supported f ε) (by simp) has hlone
  rw [hid]
  have hL : bundleLength (initialBundle f ε)+4*as.length≤5*n+1 := by
    rw [initialBundle_word_length]
    omega
  have hbound := norm_iterated_sum_le E as (initialBundle f ε) (5*n+1) hL ψ C hψ hψ₁ hC (by
    intro t ht
    apply hb ((singletonLabels f)) t.2 (singletonLabels_card_le f)
    · simpa [as] using iterateCorrections_supported ∅ as (initialBundle f ε)
        (initialBundle_supported f ε) (by simp) has t ht
    · exact primitiveBundle_iterateCorrections as (initialBundle f ε)
        (initialBundle_primitive f ε) t ht
    · exact iterateCorrections_roots as (initialBundle f ε) t ht
    · have h := iterateCorrections_word_length as (initialBundle f ε) t ht
      rw [initialBundle_word_length] at h
      omega)
  simp only [initialBundle_degree,hlen,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hbound
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hψ _)
  apply mul_le_mul_of_nonneg_right _ hC
  have hbase : (1:ℝ)≤5*n+1 := by
    have hn : (0:ℝ)≤n := Nat.cast_nonneg n
    linarith
  exact pow_le_pow_right₀ hbase (by simpa [hlen] using hle)

end PolynomialWigner.FluctuationWord
