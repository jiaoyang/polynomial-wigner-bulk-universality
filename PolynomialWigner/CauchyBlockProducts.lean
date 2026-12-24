import PolynomialWigner.CauchyPairProducts

/-! Finite product partitions for the two sign blocks of a Cauchy matrix. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {ι M : Type*} [Fintype ι] [CommMonoid M]

theorem prod_prod_partition (p : ι → Prop) [DecidablePred p] (f : ι → ι → M) :
    (∏ i, ∏ j, f i j) =
      ((∏ i : {i // p i}, ∏ j : {i // p i}, f i j) *
        (∏ i : {i // ¬p i}, ∏ j : {i // ¬p i}, f i j)) *
      ((∏ i : {i // p i}, ∏ j : {i // ¬p i}, f i j) *
        (∏ i : {i // ¬p i}, ∏ j : {i // p i}, f i j)) := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  simp_rw [← Fintype.prod_subtype_mul_prod_subtype p (fun j => f _ j)]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

theorem ordered_symmetric_prod_partition [LinearOrder ι]
    (p : ι → Prop) [DecidablePred p] (f : ι → ι → M)
    (hf : ∀ i j, f i j=f j i) :
    (∏ i, ∏ j, if i<j then f i j else 1) =
      ((∏ i : {i // p i}, ∏ j : {i // p i}, if i<j then f i j else 1) *
        (∏ i : {i // ¬p i}, ∏ j : {i // ¬p i}, if i<j then f i j else 1)) *
      (∏ i : {i // p i}, ∏ j : {i // ¬p i}, f i j) := by
  classical
  rw [prod_prod_partition p]
  congr 1
  rw [Finset.prod_comm (f := fun (i : {i // ¬p i}) (j : {i // p i}) =>
    if (i : ι)<j then f i j else 1)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hne : (i : ι)≠j := by
    intro h
    exact j.property (h ▸ i.property)
  rcases lt_or_gt_of_ne hne with h|h
  · simp [h, not_lt_of_ge h.le]
  · simp [h, not_lt_of_ge h.le, hf]

section Field
variable {K : Type*} [Field K] [LinearOrder ι]

def cauchyPairNumerator (u v : ι → K) : K :=
  ∏ i, ∏ j, if i<j then (u j-u i)*(v i-v j) else 1

def cauchyPairDenominator (u v : ι → K) : K := ∏ i, ∏ j, (u i-v j)

theorem cauchyPairNumerator_ne_zero (u v : ι → K)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    cauchyPairNumerator u v ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split_ifs with h
  · exact mul_ne_zero (sub_ne_zero.mpr (hu.ne (ne_of_gt h)))
      (sub_ne_zero.mpr (hv.ne (ne_of_lt h)))
  · exact one_ne_zero

theorem cauchyPairDenominator_ne_zero (u v : ι → K) (h : ∀ i j, u i≠v j) :
    cauchyPairDenominator u v ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr
    (fun j _ => sub_ne_zero.mpr (h i j)))

theorem cauchy_block_ratio (p : ι → Prop) [DecidablePred p] (u v : ι → K)
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i≠v j) :
    (Matrix.det (fun i j : {i // p i} => (u i-v j)⁻¹) *
      Matrix.det (fun i j : {i // ¬p i} => (u i-v j)⁻¹)) /
        Matrix.det (fun i j => (u i-v j)⁻¹) =
      ((∏ i : {i // p i}, ∏ j : {i // ¬p i}, (u i-v j)) *
        (∏ i : {i // ¬p i}, ∏ j : {i // p i}, (u i-v j))) /
      (∏ i : {i // p i}, ∏ j : {i // ¬p i}, (u i-u j)*(v j-v i)) := by
  classical
  let uf : {i // p i} → K := fun i => u i
  let vf : {i // p i} → K := fun i => v i
  let ut : {i // ¬p i} → K := fun i => u i
  let vt : {i // ¬p i} → K := fun i => v i
  let A := cauchyPairNumerator uf vf
  let B := cauchyPairNumerator ut vt
  let D := cauchyPairDenominator uf vf
  let E := cauchyPairDenominator ut vt
  let X := (∏ i : {i // p i}, ∏ j : {i // ¬p i}, (u i-v j)) *
        (∏ i : {i // ¬p i}, ∏ j : {i // p i}, (u i-v j))
  let Z := ∏ i : {i // p i}, ∏ j : {i // ¬p i}, (u i-u j)*(v j-v i)
  have hn : cauchyPairNumerator u v=(A*B)*Z := by
    unfold cauchyPairNumerator
    rw [ordered_symmetric_prod_partition p _ (by intros; ring)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hd : cauchyPairDenominator u v=(D*E)*X := by
    simpa only [cauchyPairDenominator, D, E, X, uf, vf, ut, vt] using
      (prod_prod_partition p (fun i j => u i-v j))
  have hA : A≠0 := cauchyPairNumerator_ne_zero uf vf
    (hu.comp Subtype.val_injective) (hv.comp Subtype.val_injective)
  have hB : B≠0 := cauchyPairNumerator_ne_zero ut vt
    (hu.comp Subtype.val_injective) (hv.comp Subtype.val_injective)
  have hD : D≠0 := cauchyPairDenominator_ne_zero uf vf (fun i j => huv i j)
  have hE : E≠0 := cauchyPairDenominator_ne_zero ut vt (fun i j => huv i j)
  have hZ : Z≠0 := (mul_ne_zero_iff.mp (hn ▸ cauchyPairNumerator_ne_zero u v hu hv)).2
  have hX : X≠0 := (mul_ne_zero_iff.mp (hd ▸ cauchyPairDenominator_ne_zero u v huv)).2
  have cf := cauchy_determinant_ordered uf vf (hv.comp Subtype.val_injective)
    (fun i j => huv i j)
  have ct := cauchy_determinant_ordered ut vt (hv.comp Subtype.val_injective)
    (fun i j => huv i j)
  have ca := cauchy_determinant_ordered u v hv huv
  change Matrix.det (fun i j => (uf i-vf j)⁻¹)=A/D at cf
  change Matrix.det (fun i j => (ut i-vt j)⁻¹)=B/E at ct
  change Matrix.det (fun i j => (u i-v j)⁻¹)=cauchyPairNumerator u v /
    cauchyPairDenominator u v at ca
  change (Matrix.det (fun i j => (uf i-vf j)⁻¹) *
    Matrix.det (fun i j => (ut i-vt j)⁻¹)) / Matrix.det (fun i j => (u i-v j)⁻¹)=X/Z
  rw [cf, ct, ca, hn, hd]
  field_simp
  <;> ring

end Field

end PolynomialWigner
