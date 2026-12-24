import PolynomialWigner_Paper.WeakQUE
import PolynomialWigner.RealPowerCounting
import PolynomialWigner.MicroscopicTraceNormalization

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

def eigen {p : NCPolynomial k} (hp : SelfAdjointPolynomial p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i) : Fin N → ℝ :=
  (show (evalMatrix p X).IsHermitian from hp N X hX).eigenvalues

def Counts (x : Fin N → ℝ) (E a C : ℝ) : Prop :=
  ∀ t : ℝ, a ≤ t → radiusCount (fun i => |x i - E|) t ≤ C*N*t

theorem countPoint {p : NCPolynomial k} (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) {a : ℝ} (ha : 0 < a) (hc : 1 ≤ C)
    (ht : ∀ t : ℝ, a ≤ t → t ≤ 1 → Point (P.evaluate (upper E t) X)⁻¹ t C) :
    Counts (eigen hp X hX) E a (2*C+1) := by
  have hc' := zero_le_one.trans hc
  have h (t : ℝ) (hl : a ≤ t) (hu : t ≤ 1) :
      radiusCount (fun i => |eigen hp X hX i - E|) t ≤ (2*C*N)*t := by
    have hpos := ha.trans_le hl
    have hz : (upper E t).im ≠ 0 := by simpa [upper] using hpos.ne'
    have hm := meanBound _ hc' (ht t hl hu).block
    have he := P.distinguished_physical_trace p hp hP X hX _ hz
    rw [trace_distinguished_mul] at he
    have hs : (physicalStieltjes (eigen hp X hX) (upper E t)).im ≤ C :=
      (Complex.im_le_norm _).trans (by rw [eigen,← he]; exact (entry_op _ 0 0).trans hm)
    rw [radiusCount_abs_sub]
    exact (particleCount_le_of_physicalStieltjes_im_le hn.ne' _ E t C hpos hs).trans_eq (by ring)
  intro t hl
  exact (radiusCount_le_all_radii_of_local_bound _ _ 1 _ ha one_pos (by positivity) h t hl).trans_eq
    (by ring)

theorem Counts.tail {x : Fin N → ℝ} {a t q : ℝ} (h : Counts x E a C) (hc : 0 ≤ C)
    (ht : 0 < t) (hl : a ≤ t) (hq : 1 < q) :
    (∑ i, if t < |x i-E| then 1/|x i-E|^q else 0) ≤ realPowerTailConstant q*(C*N)*t^(1-q) :=
  inverseRealPowerTail_le_of_count_bound (fun i => |x i-E|) t (C*N) q ht (by positivity) hq
    (fun u hu => h u (hl.trans hu))

theorem Counts.sq {x : Fin N → ℝ} {a t : ℝ} (h : Counts x E a C) (hc : 0 ≤ C)
    (ht : 0 < t) (hl : a ≤ t) :
    (∑ i, if t < |x i-E| then 1/|x i-E|^2 else 0) ≤ 4*(C*N)/t :=
  inverseSquareTail_le_of_count_bound (fun i => |x i-E|) t _ ht (by positivity)
    (fun u hu => h u (hl.trans hu))

#print axioms countPoint
end PolynomialWigner.Paper45
