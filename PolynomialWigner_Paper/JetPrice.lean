import PolynomialWigner_Paper.Products
import PolynomialWigner_Paper.Orientation
import PolynomialWigner_Paper.ZeroTest

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d N k : ℕ} (P : Pencil k d) (z : ℂ) (A B K : InternalMatrix d)
set_option maxHeartbeats 1150000

def baseCost (C M : ℝ) (r : ℕ) :=
  |rawCost P C M| + ∑ a, ∑ n ∈ Finset.range (r+1),
    (|pCost (P.K a) C M n| + |yCost P (P.K a) C M n|)

variable {C M η : ℝ} {L : PairMatrix d N}

theorem costMajor (r : ℕ) :
    |rawCost P C M| ≤ baseCost P C M r ∧ ∀ a, ∀ n ≤ r,
      |pCost (P.K a) C M n| + |yCost P (P.K a) C M n| ≤ baseCost P C M r := by
  let b := fun a n => |pCost (P.K a) C M n| + |yCost P (P.K a) C M n|
  have hb (a n) : 0 ≤ b a n := by unfold b; positivity
  have hh a : 0 ≤ ∑ n ∈ Finset.range (r+1), b a n := Finset.sum_nonneg fun n _ => hb a n
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hh a),?_⟩
  intro a n hn
  apply le_add_of_nonneg_of_le (abs_nonneg _)
  exact (Finset.single_le_sum (f:=b a) (fun i _ => hb a i)
    (Finset.mem_range.mpr (show n < r+1 by omega))).trans (Finset.single_le_sum
      (f:=fun j => ∑ i ∈ Finset.range (r+1), b j i) (fun i _ => hh i) (Finset.mem_univ a))

theorem orderedPrice (hL : Valid L) (h : ∀ s, Point (invs L s) η C) (hN : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (r : ℕ) (a : Fin k) (i j : Fin N) (l : List Bool) (hl : l.length ≤ r) :
    let K := P.K a
    let V := orderedPair K i j
    (∀ s, ‖along V (entryTest A B (delta K i j s)) l L‖ ≤ baseCost P C M r) ∧
    ‖along V (fluctuation P z A B) l L‖ ≤ baseCost P C M r * N := by
  intro K V
  have he := (h false).pos
  have hd := derivativeCuts P z A B K L hL h hN ha hb hz l
  obtain ⟨hr,ht⟩ := costMajor (C:=C) (M:=M) P r
  have ht' := ht a _ hl
  have hc := (abs_nonneg _).trans hr
  have hi : η⁻¹ ≤ (N:ℝ) := (inv_le_iff_one_le_mul₀ he).mpr hN
  have hm := mul_le_mul_of_nonneg_left hi hc
  rw [← div_eq_mul_inv] at hm
  constructor
  · intro s
    apply ((hd.1 s).2 i j).trans
    exact (div_le_self (show 0 ≤ pCost K C M l.length by
      have := dimC_pos (d:=d)
      have := chainConstant_pos (d:=d) (h false).const
      have := (norm_nonneg _).trans hb
      unfold pCost sizeFactor
      positivity) hN).trans
      ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans ht'))
  apply le_trans _ hm
  by_cases hx : l = []
  · subst l
    exact (rawBound P z A B L h ha hb hz).trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans hr) he.le)
  have hn := List.length_pos_of_ne_nil hx
  have hy := ((hd.2 hn).2 i j).2.2.2.1
  apply hy.trans
  apply le_trans (div_le_div_of_nonneg_right ((le_abs_self _).trans
    ((le_add_of_nonneg_left (abs_nonneg _)).trans ht')) (by positivity))
  exact div_le_div_of_nonneg_left hc he ((le_mul_of_one_le_left he.le hN).trans_eq (by ring))

theorem blendPrice (a : EntryIndex k N) (l : List Bool) (f : List Bool → ℂ) (r : ℕ)
    (hl : l.length ≤ r) {b : ℝ} (hb : 0 ≤ b) (h : ∀ u : List Bool, u.length ≤ r → ‖f u‖ ≤ b) :
    ‖blend (coeff a) l f‖ ≤ 2^r*b := by
  apply (blendBound a l f).trans
  let t := orientations l.length
  have he : (t.map (fun _ => b)).sum = (2:ℝ)^l.length*b := by
    simp [t,(orientationsLength l.length).1]
  apply le_trans _ (he.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hb))
  apply List.sum_le_sum
  intro u hu
  exact h u (((orientationsLength _).2 _ hu).le.trans hl)

theorem entryComponents (L : PairMatrix d N) (hL : Valid L)
    (a : EntryIndex k N) (s : Bool) (l : List Bool) :
    let K := P.K a.1
    let i := a.2.1.1
    let j := a.2.1.2
    let f := fun b => along (orderedPair K i j) (entryTest A B (delta K i j b)) l L
    along (orderedPair K i j) (entryTest A B (physicalEntryDirection P.K a s)) l L =
      coeff a s false * f false + coeff a s true * f true := by
  simp only [entryDerivative _ _ _ _ _ _ hL,directionComponents,ntr,Matrix.add_mul,Matrix.smul_mul,
    physicalBlockMean_add,physicalBlockMean_smul,trace_add,trace_smul,smul_eq_mul]

#print axioms entryComponents
end PolynomialWigner.Paper45
