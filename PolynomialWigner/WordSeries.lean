import PolynomialWigner.Reciprocal
import Mathlib.Algebra.Star.Basic

/-! Noncommutative word-series convolution and conjugate reversal. -/
noncomputable section
namespace PolynomialWigner

variable {ι : Type*}

/-- Convolution over all prefix/suffix decompositions, without a finiteness
assumption on the support of either series. -/
def wordConvolution (f g : List ι → ℂ) : List ι → ℂ
  | [] => f [] * g []
  | r :: w => f [] * g (r :: w) + wordConvolution (fun v => f (r :: v)) g w

/-- The unit word series. -/
def wordSeriesUnit : List ι → ℂ
  | [] => 1
  | _ :: _ => 0

theorem wordConvolution_zero_left (g : List ι → ℂ) (w : List ι) :
    wordConvolution (fun _ => 0) g w = 0 := by
  induction w with
  | nil => simp [wordConvolution]
  | cons r w ih => simpa [wordConvolution] using ih

theorem wordConvolution_add_left (f g h : List ι → ℂ) (w : List ι) :
    wordConvolution (fun v => f v + g v) h w =
      wordConvolution f h w + wordConvolution g h w := by
  induction w generalizing f g with
  | nil => simp [wordConvolution, add_mul]
  | cons r w ih => simp only [wordConvolution, ih]; ring

theorem wordConvolution_smul_left (a : ℂ) (f g : List ι → ℂ) (w : List ι) :
    wordConvolution (fun v => a * f v) g w = a * wordConvolution f g w := by
  induction w generalizing f with
  | nil => simp [wordConvolution, mul_assoc]
  | cons r w ih => simp only [wordConvolution, ih]; ring

theorem wordConvolution_unit_right (f : List ι → ℂ) (w : List ι) :
    wordConvolution f wordSeriesUnit w = f w := by
  induction w generalizing f with
  | nil => simp [wordConvolution, wordSeriesUnit]
  | cons r w ih => simp [wordConvolution, wordSeriesUnit, ih]

theorem wordConvolution_unit_left (f : List ι → ℂ) (w : List ι) :
    wordConvolution wordSeriesUnit f w = f w := by
  cases w with
  | nil => simp [wordConvolution, wordSeriesUnit]
  | cons r w => simp [wordConvolution, wordSeriesUnit, wordConvolution_zero_left]

theorem wordConvolution_assoc (f g h : List ι → ℂ) (w : List ι) :
    wordConvolution (wordConvolution f g) h w =
      wordConvolution f (wordConvolution g h) w := by
  induction w generalizing f g h with
  | nil => simp [wordConvolution, mul_assoc]
  | cons r w ih =>
    simp only [wordConvolution]
    rw [wordConvolution_add_left, wordConvolution_smul_left, ih]
    ring

/-- The right-end version of the defining convolution recursion. -/
theorem wordConvolution_append_singleton (f g : List ι → ℂ) (w : List ι) (r : ι) :
    wordConvolution f g (w ++ [r]) =
      f (w ++ [r]) * g [] + wordConvolution f (fun v => g (v ++ [r])) w := by
  induction w generalizing f with
  | nil => simp [wordConvolution]; ring
  | cons s w ih => simp only [List.cons_append, wordConvolution, ih]; ring

/-- Involution on a word series: reverse the word and conjugate its coefficient. -/
def wordSeriesAdjoint (f : List ι → ℂ) (w : List ι) : ℂ := star (f w.reverse)

@[simp] theorem wordSeriesAdjoint_involutive (f : List ι → ℂ) :
    wordSeriesAdjoint (wordSeriesAdjoint f) = f := by
  funext w
  simp [wordSeriesAdjoint]

theorem wordSeriesAdjoint_convolution (f g : List ι → ℂ) :
    wordSeriesAdjoint (wordConvolution f g) =
      wordConvolution (wordSeriesAdjoint g) (wordSeriesAdjoint f) := by
  have h (w : List ι) :
      star (wordConvolution f g w) =
        wordConvolution (wordSeriesAdjoint g) (wordSeriesAdjoint f) w.reverse := by
    induction w generalizing f g with
    | nil => simp [wordConvolution, wordSeriesAdjoint, star_mul]
    | cons r w ih =>
      rw [wordConvolution, List.reverse_cons, wordConvolution_append_singleton]
      have hd : (fun v => wordSeriesAdjoint f (v ++ [r])) =
          wordSeriesAdjoint (fun v => f (r :: v)) := by
        funext v
        simp [wordSeriesAdjoint, List.reverse_append]
      rw [hd, ← ih]
      simp [wordSeriesAdjoint, star_add, star_mul]
  funext w
  simpa [wordSeriesAdjoint] using h w.reverse

@[simp] theorem wordSeriesAdjoint_unit : wordSeriesAdjoint (wordSeriesUnit : List ι → ℂ) =
    wordSeriesUnit := by
  funext w
  cases w using List.reverseRecOn with
  | nil => simp [wordSeriesAdjoint, wordSeriesUnit]
  | append_singleton w r ih =>
    simp [wordSeriesAdjoint, List.reverse_append, wordSeriesUnit]
    cases w <;> rfl

/-- A one-sided inverse of a symmetric word series is symmetric. The reversed
conjugate is an inverse on the other side, and associativity identifies them. -/
theorem wordSeriesAdjoint_of_left_inverse (f g : List ι → ℂ)
    (hf : wordSeriesAdjoint f = f) (hfg : wordConvolution f g = wordSeriesUnit) :
    wordSeriesAdjoint g = g := by
  have hgf : wordConvolution (wordSeriesAdjoint g) f = wordSeriesUnit := by
    have h := congrArg wordSeriesAdjoint hfg
    simpa [wordSeriesAdjoint_convolution, hf] using h
  funext w
  calc
    wordSeriesAdjoint g w = wordConvolution (wordSeriesAdjoint g) wordSeriesUnit w :=
      (wordConvolution_unit_right _ _).symm
    _ = wordConvolution (wordSeriesAdjoint g) (wordConvolution f g) w := by rw [hfg]
    _ = wordConvolution (wordConvolution (wordSeriesAdjoint g) f) g w :=
      (wordConvolution_assoc _ _ _ _).symm
    _ = g w := by rw [hgf, wordConvolution_unit_left]

end PolynomialWigner
