import PolynomialWigner_Paper.MainEstimate
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Lemma A.3 for actual directional derivatives. The matrices at the two sites
are ordered, including coincident sites. All constants are explicit. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M : ℝ} (P : Pencil k d) (z : ℂ) (A B K : InternalMatrix d)
set_option maxHeartbeats 1700000

theorem alongStar (U : PairMatrix d N) (f : PairMatrix d N → ℂ) (l : List Bool)
    (L : PairMatrix d N) :
    along U (fun T => star (f T)) l L = star (along U f l L) := by
  induction l generalizing L with
  | nil => rfl
  | cons s l ih =>
    simp only [along,ih]
    exact deriv.star

def sizeFactor (K : InternalMatrix d) (C : ℝ) (n b : ℕ) (w : ℝ) :=
  (b:ℝ) * dimC d * (‖K‖*chainConstant d C)^n * w

theorem Main.estimate {n b : ℕ} {w a : ℝ} {f : Fin N → Fin N → ℂ}
    (hc : 1 ≤ C) (hw : 0 ≤ w) (ha : 0 < a)
    (h : Main η C K n b (w/a) f) (i j : Fin N) :
    ‖f i j‖ ≤ sizeFactor K C n b w / ((N:ℝ)*a) :=
  (h.bound hc (by positivity) i j).trans_eq (by unfold sizeFactor; ring)

def pCost (K : InternalMatrix d) (C M : ℝ) (n : ℕ) :=
  sizeFactor K C (n+1) (termCount .regular n) M

def yCost (C M : ℝ) (n : ℕ) :=
  sizeFactor K C n (mainCount n) (mainCost P C M) + splitConstant P K C M n

theorem pDerivativeCuts (L : PairMatrix d N) (hL : Valid L)
    (h : ∀ s, Point (invs L s) η C) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M)
    (l : List Bool) (s : Bool) :
    let f := fun i j => along (orderedPair K i j) (entryTest A B (delta K i j s)) l L
    Main η C K (l.length+1) (termCount .regular l.length) (M/η) f ∧
      ∀ i j, ‖f i j‖ ≤ pCost K C M l.length / ((N:ℝ)*η) := by
  intro f
  have he := (h false).pos
  have hm := (norm_nonneg _).trans hb
  have hf : Main η C K (l.length+1) (termCount .regular l.length) (M/η) f := by
    have h1 : ‖A‖ / η * ‖B‖ ≤ M/η := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb) he.le
    simp only [f,entryDerivative _ _ _ _ _ _ hL,orderedValue]
    exact (pMain _ A B h l K s).mono h1 le_rfl
  exact ⟨hf,Main.estimate K (h false).const hm he hf⟩

theorem splitConstant_nonneg (hc : 1 ≤ C) (hm : 0 ≤ M) (n : ℕ) :
    0 ≤ splitConstant P K C M n :=
  mul_nonneg (by positivity)
    (add_nonneg (splitScale_nonneg P K hc hm _ _ _) (splitScale_nonneg P K hc hm _ _ _))

theorem derivativeCuts (L : PairMatrix d N) (hL : Valid L)
    (h : ∀ s, Point (invs L s) η C) (hN : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (l : List Bool) :
    (∀ s, let f := fun i j => along (orderedPair K i j) (entryTest A B (delta K i j s)) l L
          Main η C K (l.length+1) (termCount .regular l.length) (M/η) f ∧
          ∀ i j, ‖f i j‖ ≤ pCost K C M l.length / ((N:ℝ)*η)) ∧
    (0 < l.length →
      let g := mainPart P z A B (invs L) K l
      let e := splitPart P A B L K l
      Main η C K l.length (mainCount l.length) (mainCost P C M / η^2) g ∧
      ∀ i j,
        ‖e i j‖ ≤ splitConstant P K C M l.length / ((N:ℝ)^2*η^3) ∧
        along (orderedPair K i j) (fluctuation P z A B) l L = g i j - e i j ∧
        along (orderedPair K i j) (fun T => star (fluctuation P z A B T)) l L =
          star (g i j) - star (e i j) ∧
        ‖along (orderedPair K i j) (fluctuation P z A B) l L‖ ≤
          yCost P K C M l.length / ((N:ℝ)*η^2) ∧
        ‖along (orderedPair K i j) (fun T => star (fluctuation P z A B T)) l L‖ ≤
          yCost P K C M l.length / ((N:ℝ)*η^2)) := by
  refine ⟨pDerivativeCuts A B K L hL h ha hb l,?_⟩
  intro hl g e
  have hc := (h false).const
  have ht := (h false).pos
  have hm := (norm_nonneg _).trans hb
  have hg := mainEstimate P z A B K _ h ha hb hz l hl
  refine ⟨hg,?_⟩
  intro i j
  have he := splitBound P A B K _ h ha hb l i j
  have hi := separateJet P z A B L hL K l hl i j
  rw [alongStar,hi,star_sub,← star_sub,norm_star]
  refine ⟨he,rfl,rfl,?_⟩
  apply and_self_iff.mpr
  rw [yCost,add_div]
  apply (norm_sub_le _ _).trans
  apply add_le_add (Main.estimate K hc (mainCost_nonneg P hc hm) (by positivity) hg i j)
  apply he.trans
  have hn : 0 < (N:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hN) ht.le
  apply div_le_div_of_nonneg_left (splitConstant_nonneg P K hc hm _) (by positivity)
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ (N:ℝ)*η^2) hN).trans_eq (by ring)

#print axioms derivativeCuts
end PolynomialWigner.Paper45
