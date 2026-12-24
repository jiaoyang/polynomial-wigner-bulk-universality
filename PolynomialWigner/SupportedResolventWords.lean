import PolynomialWigner.ActualEntryJets
import PolynomialWigner.TraceCuts

/-!
# All-order resolvent derivatives with fixed coordinate support

Every derivative inserts a supported direction between existing blocks.
A word has one marked two-resolvent block, regardless of its derivative order.
Entrywise multiplication at a supported direction sums only over the fixed
support, so its cost is independent of the matrix size.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

section SupportedSandwich
variable {n R : Type*} [Fintype n] [NormedRing R]

theorem supported_sandwich_entry (A U B : Matrix n n R) (S : Finset n)
    (hU : ∀ i j, i ∉ S ∨ j ∉ S → U i j = 0) (i j : n) :
    (A*U*B) i j = ∑ b ∈ S, ∑ a ∈ S, A i a * U a b * B b j := by
  simp only [Matrix.mul_apply,Finset.sum_mul]
  apply Eq.trans (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  · apply Finset.sum_congr rfl
    intro v hv
    apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro w _ hw
    rw [hU w v (Or.inl hw),mul_zero,zero_mul]
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro w hw
    rw [hU w v (Or.inr hv),mul_zero,zero_mul]

/-- Multiplication at a supported entry direction has no dimension factor. -/
theorem norm_supported_sandwich_entry_le (A U B : Matrix n n R) (S : Finset n)
    (hU : ∀ i j, i ∉ S ∨ j ∉ S → U i j = 0)
    (a u b : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (_hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hUb : ∀ i j, ‖U i j‖ ≤ u) (hB : ∀ i j, ‖B i j‖ ≤ b)
    (i j : n) : ‖(A*U*B) i j‖ ≤ ((S.card : ℝ)^2*u)*a*b := by
  rw [supported_sandwich_entry A U B S hU i j]
  apply (norm_sum_le _ _).trans
  calc
    (∑ v ∈ S, ‖∑ w ∈ S, A i w*U w v*B v j‖) ≤ ∑ _v ∈ S, ∑ _w ∈ S, a*u*b := by
      apply Finset.sum_le_sum
      intro v hv
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro w hw
      exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (hA i w) (hUb w v) (norm_nonneg _) ha))
        (hB v j) (norm_nonneg _) (mul_nonneg ha hu))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end SupportedSandwich

/-- A word formed from single resolvents, one regular two-resolvent atom,
and products joined by a fixed supported coordinate direction. -/
inductive SupportedResolventWord where
  | zero : SupportedResolventWord
  | single : Bool → SupportedResolventWord
  | regular : SupportedResolventWord
  | add : SupportedResolventWord → SupportedResolventWord → SupportedResolventWord
  | join : Bool → SupportedResolventWord → SupportedResolventWord → SupportedResolventWord

namespace SupportedResolventWord

def eval {A : Type*} [Zero A] [Add A] [Mul A]
    (G : Bool → A) (Y : A) (U : Bool → A) : SupportedResolventWord → A
  | .zero => 0
  | .single s => G s
  | .regular => Y
  | .add e f => eval G Y U e + eval G Y U f
  | .join b e f => eval G Y U e * U b * eval G Y U f

def differentiate (b : Bool) : SupportedResolventWord → SupportedResolventWord
  | .zero => .zero
  | .single s => .join b (.single s) (.single s)
  | .regular => .add (.join b (.single false) .regular) (.join b .regular (.single true))
  | .add e f => .add (differentiate b e) (differentiate b f)
  | .join c e f => .add (.join c (differentiate b e) f) (.join c e (differentiate b f))

/-- Number of long blocks in a monomial, maximized over the finite sum. -/
def regularDegree : SupportedResolventWord → ℕ
  | .zero => 0
  | .single _ => 0
  | .regular => 1
  | .add e f => max (regularDegree e) (regularDegree f)
  | .join _ e f => regularDegree e + regularDegree f

/-- The marked regular block is never duplicated by differentiation. -/
theorem regularDegree_differentiate (b : Bool) (e : SupportedResolventWord) :
    regularDegree (differentiate b e) ≤ regularDegree e := by
  induction e with
  | zero => exact le_rfl
  | single s => exact le_rfl
  | regular => exact le_rfl
  | add e f he hf => exact max_le_max he hf
  | join c e f he hf => exact max_le (Nat.add_le_add_right he _) (Nat.add_le_add_left hf _)

theorem regularDegree_iterate (b : Bool) (e : SupportedResolventWord) (m : ℕ) :
    regularDegree ((differentiate b)^[m] e) ≤ regularDegree e := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (regularDegree_differentiate _ _).trans ih

/-- All constants in an entrywise bound; it depends on the word and support
size, but not on the physical matrix dimension. -/
def boundConstant (M D : ℝ) : SupportedResolventWord → ℝ
  | .zero => 0
  | .single _ => M
  | .regular => 1
  | .add e f => boundConstant M D e + boundConstant M D f
  | .join _ e f => D * boundConstant M D e * boundConstant M D f

theorem boundConstant_nonneg (M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) (e : SupportedResolventWord) :
    0 ≤ boundConstant M D e := by
  induction e with
  | zero => exact le_rfl
  | single s => exact hM
  | regular => exact zero_le_one
  | add e f he hf => exact add_nonneg he hf
  | join b e f he hf => exact mul_nonneg (mul_nonneg hD he) hf

/-- Increasing the dimension-free block and support bounds increases only
the finite derivative constant. -/
theorem boundConstant_mono (M D M' D' : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hMM : M ≤ M') (hDD : D ≤ D') (e : SupportedResolventWord) :
    boundConstant M D e ≤ boundConstant M' D' e := by
  induction e with
  | zero => exact le_rfl
  | single s => exact hMM
  | regular => exact le_rfl
  | add e f he hf => exact add_le_add he hf
  | join b e f he hf =>
    exact mul_le_mul (mul_le_mul hDD he (boundConstant_nonneg _ _ hM hD e) (hD.trans hDD))
      hf (boundConstant_nonneg _ _ hM hD f)
      (mul_nonneg (hD.trans hDD) (boundConstant_nonneg _ _ (hM.trans hMM) (hD.trans hDD) e))

/-- The only matrix-size-dependent factor is the original regular block. -/
theorem norm_eval_entry_le {n R : Type*} [Fintype n] [NormedRing R]
    (e : SupportedResolventWord) (G : Bool → Matrix n n R) (Y : Matrix n n R)
    (U : Bool → Matrix n n R) (S : Finset n) (M D Z : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hZ : 1 ≤ Z)
    (hG : ∀ s i j, ‖G s i j‖ ≤ M) (hY : ∀ i j, ‖Y i j‖ ≤ Z)
    (hU : ∀ s i j, i ∉ S ∨ j ∉ S → U s i j = 0)
    (hUb : ∀ s i j, ‖U s i j‖ ≤ D) (i j : n) :
    ‖eval G Y U e i j‖ ≤ boundConstant M ((S.card : ℝ)^2*D) e * Z ^ regularDegree e := by
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  induction e generalizing i j with
  | zero => simp [eval,boundConstant,regularDegree]
  | single s => simpa [eval,boundConstant,regularDegree] using hG s i j
  | regular => simpa [eval,boundConstant,regularDegree] using hY i j
  | add e f he hf =>
    apply (norm_add_le _ _).trans
    apply (add_le_add (he i j) (hf i j)).trans
    simp only [boundConstant,regularDegree,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (le_max_left _ _))
        (boundConstant_nonneg _ _ hM (by positivity) e))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (le_max_right _ _))
        (boundConstant_nonneg _ _ hM (by positivity) f))
  | join b e f he hf =>
    apply (norm_supported_sandwich_entry_le (eval G Y U e) (U b) (eval G Y U f) S (hU b)
      (boundConstant M ((S.card : ℝ)^2*D) e * Z ^ regularDegree e) D
      (boundConstant M ((S.card : ℝ)^2*D) f * Z ^ regularDegree f)
      (mul_nonneg (boundConstant_nonneg _ _ hM (by positivity) e) (pow_nonneg hZ₀ _)) hD
      (mul_nonneg (boundConstant_nonneg _ _ hM (by positivity) f) (pow_nonneg hZ₀ _))
      he (hUb b) hf i j).trans_eq
    simp only [boundConstant,regularDegree,pow_add]
    ring

end SupportedResolventWord
end PolynomialWigner
