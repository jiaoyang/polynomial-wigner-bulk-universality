import PolynomialWigner.MaskedCauchyBlocks

/-! Exact product transport under a matching of the complementary sign populations. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open CMS

 theorem crossSameProduct_matching {q : ℕ} (ε η : Fin q → Bool) (u v : Fin q → ℂ)
    (p : Equiv.Perm (Fin q)) (hp : ∀j,η (p j)=!(ε j)) :
    crossSameProduct ε η u v = ∏i,∏j,if ε i≠ε j then u i-v (p j) else 1 := by
  rw [crossSameProduct_eq]
  apply Finset.prod_congr rfl
  intro i _
  symm
  apply Fintype.prod_equiv p
  intro j
  rw [hp]
  cases ε i <;> cases ε j <;> rfl

lemma falseTrueDifference_eq_double {q : ℕ} (σ : Fin q → Bool) (z : Fin q → ℂ) :
    falseTrueDifference σ z = ∏i,∏j,if σ i=false ∧ σ j=true then z i-z j else 1 := by
  simp only [falseTrueDifference,falseTruePairs,Finset.prod_filter,Fintype.prod_prod_type]

lemma prod_false_true_subtypes {q : ℕ} (ε : Fin q → Bool) (f : Fin q → Fin q → ℂ) :
    (∏i,∏j,if ε i=false ∧ ε j≠false then f i j else 1) =
      ∏i : {i : Fin q // ε i=false},∏j : {j : Fin q // ε j≠false},f i j := by
  classical
  simp_rw [ite_and]
  have hi (i : Fin q) : (∏j,if ε i=false then (if ε j≠false then f i j else 1) else 1) =
      if ε i=false then ∏j,if ε j≠false then f i j else 1 else 1 := by
    by_cases h : ε i=false <;> simp [h]
  simp_rw [hi]
  rw [← Finset.prod_filter,Finset.prod_subtype (p := fun i : Fin q => ε i=false) _ (by simp)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter,Finset.prod_subtype (p := fun j : Fin q => ε j≠false) _ (by simp)]

theorem falseTrueDifference_subtypes {q : ℕ} (ε : Fin q → Bool) (u : Fin q → ℂ) :
    falseTrueDifference ε u =
      ∏i : {i : Fin q // ε i=false},∏j : {j : Fin q // ε j≠false},(u i-u j) := by
  rw [falseTrueDifference_eq_double,← prod_false_true_subtypes ε (fun i j => u i-u j)]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  cases ε j <;> simp

 theorem falseTrueDifference_matching {q : ℕ} (ε η : Fin q → Bool) (v : Fin q → ℂ)
    (p : Equiv.Perm (Fin q)) (hp : ∀j,η (p j)=!(ε j)) :
    falseTrueDifference η v =
      ∏i : {i : Fin q // ε i=false},∏j : {j : Fin q // ε j≠false},(v (p j)-v (p i)) := by
  rw [falseTrueDifference_eq_double,← prod_false_true_subtypes ε (fun i j => v (p j)-v (p i))]
  have he : (∏i,∏j,if ε i=false ∧ ε j≠false then v (p j)-v (p i) else 1) =
      ∏i,∏j,if η (p i)=false ∧ η (p j)=true then v (p i)-v (p j) else 1 := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rw [hp,hp]
    cases ε i <;> cases ε j <;> simp
  rw [he]
  symm
  apply Fintype.prod_equiv p
  intro i
  exact Fintype.prod_equiv p _ _ (fun _ => rfl)

end PolynomialWigner
