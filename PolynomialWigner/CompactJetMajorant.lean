import PolynomialWigner.ActualTestJetBounds
import PolynomialWigner.JetPolynomialGrowth
import PolynomialWigner.PolynomialGrowth
import Mathlib.Topology.Order.Compact

/-! A concrete continuous Taylor majorant obtained by compact maximization. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- A fixed compact parameter square for all entry-replacement boxes. -/
def entryUnitSquare : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

theorem entryUnitSquare_compact : IsCompact entryUnitSquare := isCompact_Icc.prod isCompact_Icc

theorem entryUnitSquare_zero : (0,0) ∈ entryUnitSquare :=
  ⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩

section EntryContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contract the two real coordinates of one complex entry independently. -/
def contractEntry (a : ι) (z : ι → ℂ) (t : ℝ × ℝ) : ι → ℂ :=
  fun j => if j=a then ⟨t.1*(z a).re,t.2*(z a).im⟩ else z j

omit [Fintype ι] in
theorem continuous_contractEntry (a : ι) :
    Continuous (fun p : (ι → ℂ) × (ℝ × ℝ) => contractEntry a p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases h : j=a
  · simp only [contractEntry,if_pos h]
    have hh : Continuous (fun p : (ι → ℂ) × (ℝ × ℝ) =>
        ((p.2.1*(p.1 a).re : ℝ) : ℂ) + ((p.2.2*(p.1 a).im : ℝ) : ℂ)*Complex.I) := by fun_prop
    convert hh using 1
    funext p
    apply Complex.ext <;> simp
  · simpa only [contractEntry,if_neg h] using (continuous_apply j).comp continuous_fst

/-- Componentwise real contraction decreases the complex norm. -/
theorem complex_contract_norm_le (z : ℂ) (t : ℝ × ℝ) (ht : t ∈ entryUnitSquare) :
    ‖(⟨t.1*z.re,t.2*z.im⟩ : ℂ)‖ ≤ ‖z‖ := by
  have hx : |t.1| ≤ 1 := abs_le.mpr ht.1
  have hy : |t.2| ≤ 1 := abs_le.mpr ht.2
  rw [Complex.norm_def,Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply]
  have hx' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg z.re)
  have hy' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 2) (sq_nonneg z.im)
  nlinarith [sq_abs t.1,sq_abs t.2]

omit [Fintype ι] in
theorem contractEntry_norm_le (a : ι) (z : ι → ℂ) (t : ℝ × ℝ)
    (ht : t ∈ entryUnitSquare) (j : ι) : ‖contractEntry a z t j‖ ≤ ‖z j‖ := by
  by_cases h : j=a
  · subst j
    simpa only [contractEntry,if_pos rfl] using complex_contract_norm_le (z a) t ht
  · simp [contractEntry,h]

/-- The rough entry norm envelope does not increase anywhere in the Taylor box. -/
theorem entryNormEnvelope_contract_le (a : ι) (z : ι → ℂ) (t : ℝ × ℝ)
    (ht : t ∈ entryUnitSquare) : entryNormEnvelope (contractEntry a z t) ≤ entryNormEnvelope z := by
  exact add_le_add_left (Finset.sum_le_sum (fun j _ => contractEntry_norm_le a z t ht j)) 1

private theorem exists_real_contraction (s x : ℝ) (h : |s| ≤ |x|) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, t*x=s := by
  by_cases hx : x=0
  · subst x
    have hs : s=0 := abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))
    exact ⟨0,by norm_num,by simp [hs]⟩
  · refine ⟨s/x,?_,div_mul_cancel₀ s hx⟩
    apply abs_le.mp
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hx)).mpr h

/-- The compact parametrization covers the full real-coordinate Taylor box. -/
theorem replaceEntry_eq_contract (a : ι) (x : ℂ) (y : OtherEntry a → ℂ)
    (s t : ℝ) (hs : |s| ≤ |x.re|) (ht : |t| ≤ |x.im|) :
    ∃ v ∈ entryUnitSquare, replaceEntry a (⟨s,t⟩ : ℂ) y =
      contractEntry a (replaceEntry a x y) v := by
  obtain ⟨u,hu,heu⟩ := exists_real_contraction s x.re hs
  obtain ⟨v,hv,hev⟩ := exists_real_contraction t x.im ht
  refine ⟨(u,v),⟨hu,hv⟩,?_⟩
  funext j
  by_cases h : j=a
  · subst j
    simp [contractEntry,heu,hev]
  · simp [contractEntry,replaceEntry,h]

/-- The exact supremum of one derivative norm on the compact replacement box. -/
def entryDerivativeSup (D : (ι → ℂ) → ℂ) (a : ι) (z : ι → ℂ) : ℝ :=
  sSup ((fun t => ‖D (contractEntry a z t)‖) '' entryUnitSquare)

omit [Fintype ι] in
theorem continuous_entryDerivativeSup (D : (ι → ℂ) → ℂ) (hD : Continuous D) (a : ι) :
    Continuous (entryDerivativeSup D a) := by
  exact entryUnitSquare_compact.continuous_sSup ((hD.comp (continuous_contractEntry a)).norm)

omit [Fintype ι] in
theorem entryDerivativeSup_nonneg (D : (ι → ℂ) → ℂ) (hD : Continuous D) (a : ι) (z : ι → ℂ) :
    0 ≤ entryDerivativeSup D a z := by
  apply (norm_nonneg (D (contractEntry a z (0,0)))).trans
  unfold entryDerivativeSup
  apply le_csSup _ (Set.mem_image_of_mem (fun t => ‖D (contractEntry a z t)‖) entryUnitSquare_zero)
  exact entryUnitSquare_compact.bddAbove_image
    (((hD.comp (continuous_contractEntry a)).norm).comp (Continuous.prodMk_right z)).continuousOn

omit [Fintype ι] in
theorem norm_le_entryDerivativeSup (D : (ι → ℂ) → ℂ) (hD : Continuous D) (a : ι) (z : ι → ℂ)
    (t : ℝ × ℝ) (ht : t ∈ entryUnitSquare) : ‖D (contractEntry a z t)‖ ≤ entryDerivativeSup D a z := by
  apply le_csSup _ (Set.mem_image_of_mem _ ht)
  exact entryUnitSquare_compact.bddAbove_image
    (((hD.comp (continuous_contractEntry a)).norm).comp (Continuous.prodMk_right z)).continuousOn

omit [Fintype ι] in
theorem entryDerivativeSup_le (D : (ι → ℂ) → ℂ) (a : ι) (z : ι → ℂ) (A : ℝ)
    (h : ∀ t ∈ entryUnitSquare, ‖D (contractEntry a z t)‖ ≤ A) : entryDerivativeSup D a z ≤ A := by
  apply csSup_le ⟨_,Set.mem_image_of_mem _ entryUnitSquare_zero⟩
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

/-- A finite sum of exact derivative suprema is a concrete Taylor majorant. -/
def entryJetMajorant (D : (ℕ × ℕ) → (ι → ℂ) → ℂ) (a : ι) (L : ℕ) (z : ι → ℂ) : ℝ :=
  ∑ q ∈ cumulantRectangle (L+1,L+1), entryDerivativeSup (D q) a z

omit [Fintype ι] in
theorem continuous_entryJetMajorant (D : (ℕ × ℕ) → (ι → ℂ) → ℂ)
    (hD : ∀ q, Continuous (D q)) (a : ι) (L : ℕ) : Continuous (entryJetMajorant D a L) := by
  apply continuous_finset_sum
  intro q hq
  exact continuous_entryDerivativeSup (D q) (hD q) a

omit [Fintype ι] in
theorem entryJetMajorant_nonneg (D : (ℕ × ℕ) → (ι → ℂ) → ℂ)
    (hD : ∀ q, Continuous (D q)) (a : ι) (L : ℕ) (z : ι → ℂ) : 0 ≤ entryJetMajorant D a L z :=
  Finset.sum_nonneg (fun q _ => entryDerivativeSup_nonneg (D q) (hD q) a z)

/-- The concrete majorant bounds every required derivative throughout the
replacement rectangle, exactly as required by the averaged cumulant theorem. -/
theorem norm_derivative_le_entryJetMajorant (D : (ℕ × ℕ) → (ι → ℂ) → ℂ)
    (hD : ∀ q, Continuous (D q)) (a : ι) (L : ℕ) (q : ℕ × ℕ)
    (hq : q ∈ cumulantRectangle (L+1,L+1)) (x : ℂ) (y : OtherEntry a → ℂ)
    (s t : ℝ) (hs : |s| ≤ |x.re|) (ht : |t| ≤ |x.im|) :
    ‖D q (replaceEntry a (⟨s,t⟩ : ℂ) y)‖ ≤ entryJetMajorant D a L (replaceEntry a x y) := by
  obtain ⟨v,hv,he⟩ := replaceEntry_eq_contract a x y s t hs ht
  rw [he]
  exact (norm_le_entryDerivativeSup (D q) (hD q) a _ v hv).trans
    (Finset.single_le_sum (fun p _ => entryDerivativeSup_nonneg (D p) (hD p) a _) hq)

omit [Fintype ι] in
/-- Pointwise good-event derivative bounds survive compact maximization. -/
theorem entryJetMajorant_le (D : (ℕ × ℕ) → (ι → ℂ) → ℂ) (a : ι) (L : ℕ)
    (z : ι → ℂ) (A : (ℕ × ℕ) → ℝ)
    (h : ∀ q ∈ cumulantRectangle (L+1,L+1), ∀ t ∈ entryUnitSquare,
      ‖D q (contractEntry a z t)‖ ≤ A q) :
    entryJetMajorant D a L z ≤ ∑ q ∈ cumulantRectangle (L+1,L+1), A q := by
  exact Finset.sum_le_sum (fun q hq => entryDerivativeSup_le (D q) a z (A q) (h q hq))

/-- Ordinary polynomial growth of one actual derivative controls its entire
replacement-box supremum, with the same rough envelope power. -/
theorem entryDerivativeSup_polynomialBound (D : (ι → ℂ) → ℂ)
    (hD : Continuous D) (a : ι) (hpoly : NormPolynomialBound entryNormEnvelope D) :
    NormPolynomialBound entryNormEnvelope (entryDerivativeSup D a) := by
  obtain ⟨C,hC,m,hpoly⟩ := hpoly
  refine ⟨C,hC,m,fun z => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (entryDerivativeSup_nonneg D hD a z)]
  apply entryDerivativeSup_le
  intro t ht
  apply (hpoly (contractEntry a z t)).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (entryNormEnvelope_one_le _))
      (entryNormEnvelope_contract_le a z t ht) m) hC

/-- A finite sum of polynomially bounded functions is polynomially bounded. -/
theorem normPolynomialBound_finset_sum {Z A J : Type*} [NormedAddCommGroup A]
    (R : Z → ℝ) (hR : ∀ z, 1 ≤ R z) (s : Finset J) (f : J → Z → A)
    (hf : ∀ j ∈ s, NormPolynomialBound R (f j)) :
    NormPolynomialBound R (fun z => ∑ j ∈ s, f j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (NormPolynomialBound.constant (R := R) (0 : A))
  | @insert j s hj ih =>
    have hsum := (hf j (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) hR
    simpa only [Finset.sum_insert hj] using hsum

/-- Compact box maximization preserves polynomial growth of every actual
jet derivative. The finite Taylor order changes only the polynomial bound. -/
theorem entryJetMajorant_polynomialBound (D : (ℕ × ℕ) → (ι → ℂ) → ℂ)
    (hD : ∀ q, Continuous (D q)) (a : ι) (L : ℕ)
    (hpoly : ∀ q ∈ cumulantRectangle (L+1,L+1), NormPolynomialBound entryNormEnvelope (D q)) :
    NormPolynomialBound entryNormEnvelope (entryJetMajorant D a L) :=
  normPolynomialBound_finset_sum entryNormEnvelope entryNormEnvelope_one_le _ _
    (fun q hq => entryDerivativeSup_polynomialBound (D q) (hD q) a (hpoly q hq))

end EntryContraction
end PolynomialWigner
