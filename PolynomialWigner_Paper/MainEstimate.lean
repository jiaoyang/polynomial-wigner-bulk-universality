import PolynomialWigner_Paper.SplitEstimate

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M : ℝ} (P : Pencil k d) (z : ℂ) (A B K : InternalMatrix d)
set_option maxHeartbeats 1300000

def mainCost (C M : ℝ) :=
  let v := varianceCost P
  (M*M + M*(v*C) + v*(C*M)) + (M + M*(v*(blockConstant d*C)))

theorem mainCost_nonneg (hc : 1 ≤ C) (hm : 0 ≤ M) : 0 ≤ mainCost P C M := by
  have h := zero_le_one.trans hc
  have hv : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := blockConstant_nonneg (d:=d)
  unfold mainCost
  dsimp only
  positivity

theorem coeffBound (R : PairMatrix d N) (h : ∀ s, Point (R s) η C)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M) :
    let G := mean (singleBlock R false)
    let H := mean (singleBlock R true)
    let Y := mean (pairBlock R A)
    ‖longCoeff P z B G H‖ ≤ mainCost P C M ∧
    ‖firstCoeff P B Y‖ ≤ mainCost P C M / η ∧
    ‖secondCoeff P A B Y‖ ≤ mainCost P C M / η := by
  intro G H Y
  have hg : ‖G‖ ≤ C := (h false).prior.avg
  have hh : ‖H‖ ≤ C := (h true).prior.avg
  have he := (h false).pos
  have hs := (h false).small
  have hc := zero_le_one.trans (h false).const
  have hm := (norm_nonneg _).trans hb
  have hv : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := blockConstant_nonneg (d:=d)
  have hy : ‖Y‖ ≤ blockConstant d*C/η :=
    (pairMean R A h).trans (mul_le_of_le_one_right (by positivity) ha)
  have hx : M + M*(varianceCost P * (blockConstant d*C/η)) ≤ mainCost P C M / η := by
    rw [← mul_div_assoc,← mul_div_assoc]
    apply (add_le_add_right (le_div_self hm he hs) _).trans
    rw [← add_div]
    unfold mainCost
    dsimp only
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.le
  refine ⟨?_,?_,?_⟩
  · unfold longCoeff
    apply (norm_sub_le _ _).trans
    apply le_trans _ (le_add_of_nonneg_right (by positivity :
      0 ≤ M + M*(varianceCost P*(blockConstant d*C))))
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      apply add_le_add
      · exact (norm_mul_le _ _).trans (mul_le_mul hb hz (norm_nonneg _) hm)
      · exact (norm_mul_le _ _).trans (mul_le_mul hb
          ((varianceBound P _).trans (mul_le_mul_of_nonneg_left hg hv)) (norm_nonneg _) hm)
    · exact (varianceBound P _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul hh hb (norm_nonneg _) hc)) hv)
  · rw [firstCoeff,norm_neg]
    apply le_trans _ hx
    apply le_trans _ (le_add_of_nonneg_left hm)
    apply (varianceBound P _).trans
    exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hy hb (norm_nonneg _) (by positivity))) hv).trans_eq (by ring)
  · rw [secondCoeff]
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    apply le_trans _ hx
    exact add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hb))
      ((norm_mul_le _ _).trans (mul_le_mul hb ((varianceBound _ _).trans
        (mul_le_mul_of_nonneg_left hy hv)) (norm_nonneg _) hm))

def mainCount (n : ℕ) :=
  termCount .regular n + termCount (.single false) n + termCount (.single true) n

theorem mainEstimate (R : PairMatrix d N) (h : ∀ s, Point (R s) η C)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (l : List Bool) (hl : 0 < l.length) :
    Main η C K l.length (mainCount l.length) (mainCost P C M / η^2) (mainPart P z A B R K l) := by
  let G := mean (singleBlock R false)
  let H := mean (singleBlock R true)
  let Y := mean (pairBlock R A)
  have he := (h false).pos
  have hm := (norm_nonneg _).trans hb
  obtain ⟨h1,h2,h3⟩ := coeffBound P z A B R h ha hb hz
  have hlong : (‖A‖/η)^1*‖longCoeff P z B G H‖/η ≤ mainCost P C M / η^2 := by
    rw [pow_one,div_mul_eq_mul_div,div_div,← sq]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) ha).trans h1)
      (sq_nonneg _)
  have hshort (D : InternalMatrix d) (hd : ‖D‖ ≤ mainCost P C M / η) :
      (‖A‖/η)^0*‖D‖/η ≤ mainCost P C M / η^2 := by
    rw [pow_zero,one_mul,sq,← div_div]
    exact div_le_div_of_nonneg_right hd he.le
  exact (((jetMain R A _ h _ homogeneousRegular le_rfl l hl K).mono hlong le_rfl).add
    ((jetMain R A _ h _ (homogeneousSingle false) zero_le_one l hl K).mono
      (hshort (firstCoeff P B Y) h2) le_rfl)).add
    ((jetMain R A _ h _ (homogeneousSingle true) zero_le_one l hl K).mono
      (hshort (secondCoeff P A B Y) h3) le_rfl)

#print axioms mainEstimate
end PolynomialWigner.Paper45
