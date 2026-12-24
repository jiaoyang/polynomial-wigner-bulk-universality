import PolynomialWigner_Paper.JetPrice
import PolynomialWigner_Paper.RoughPoint

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {d N k : ℕ} (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1200000

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem realP (D : Blocks d N) : SmoothPair ℝ (entryTest A B D) :=
  (smoothP _ _ _).restrict_scalars ℝ
theorem realY : SmoothPair ℝ (fluctuation (N:=N) P z A B) :=
  (smoothY _ _ _ _).restrict_scalars ℝ
end

open scoped Matrix.L2OpNorm

def price (C M : ℝ) (r m n : ℕ) :=
  let b := 2^r * baseCost P C M r
  2^r*(2^r*(2*b*(2^r*b)^m)*(2^r*b)^n)

theorem productPrice {C M η : ℝ} {L : PairMatrix d N} (hL : Valid L)
    (h : ∀ s, Point (invs L s) η C) (hN : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (r m n : ℕ) (a : EntryIndex k N) (s : Bool) :
    JetBound L (P.actualHermitianDirections a) r (price P C M r m n * (N:ℝ)^(m+n))
      (productTest P z A B (physicalEntryDirection P.K a s) m n) := by
  let U := P.actualHermitianDirections a
  let D := physicalEntryDirection P.K a s
  let b := 2^r * baseCost P C M r
  have hc := (abs_nonneg _).trans (costMajor (C:=C) (M:=M) P r).1
  have hu := orderedPrice P z A B hL h hN ha hb hz r a.1 a.2.1.1 a.2.1.2
  have hp : JetBound L U r (2*b) (entryTest A B D) := by
    refine ⟨realP _ _ _,?_⟩
    intro l hl
    rw [alongComponents (combinesActual P a) (smoothP _ _ _) l L hL]
    unfold b
    rw [mul_left_comm]
    apply blendPrice _ _ _ r hl (by positivity)
    intro u hu'
    rw [entryComponents P A B L hL a s u,two_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add <;> rw [norm_mul] <;>
      exact (mul_le_of_le_one_left (norm_nonneg _) (coeffNorm _ _ _)).trans ((hu u hu').1 _)
  have hy : JetBound L U r (b * N) (fluctuation P z A B) := by
    refine ⟨realY _ _ _ _,?_⟩
    intro l hl
    rw [alongComponents (combinesActual P a) (smoothY _ _ _ _) l L hL]
    unfold b
    rw [mul_assoc]
    exact blendPrice _ _ _ r hl (by positivity) (fun u hu' => (hu _ hu').2)
  have ht := (hp.mul (hy.pow hL m) hL).mul (hy.star.pow hL n) hL
  have he : 2^r * (2^r * (2*b*(2^r*(b*N))^m)*(2^r*(b*N))^n) =
      price P C M r m n * (N:ℝ)^(m+n) := by
    unfold price b
    simp only [mul_pow,pow_add]
    ring
  rw [he] at ht
  exact ht

theorem testsPrice {C M η : ℝ} (w : ℂ) {p : NCPolynomial k} (hp : P.Realizes p)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (x : Config k N)
    (h : ∀ s, Point (invs (input P z w x) s) η C) (hN : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hc : ‖P.constant z‖ ≤ M)
    (r m n : ℕ) (v : Coord k N) (q : ℕ × ℕ) (hq : q ∈ cumulantRectangle (r,r)) :
    ‖tests P z w A B m n v q x‖ ≤ price P C M (2*r) m n * (N:ℝ)^(m+n) := by
  apply (productPrice P z A B (inputValid P z w hp hz hw x) h hN ha hb hc (2*r)
    m n v.1 v.2).bound (orders q)
  rw [ordersLength]
  rw [mem_cumulantRectangle] at hq
  omega

#print axioms testsPrice
end PolynomialWigner.Paper45
