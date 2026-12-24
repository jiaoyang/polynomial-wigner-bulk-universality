import PolynomialWigner.FockCommutator
import PolynomialWigner.Algebra

/-! Exact mixed-moment recursion for the concrete semicircular Fock family.
The recursion is the free Gaussian integration-by-parts identity, proved from
bounded operators, and determines every mixed moment recursively. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.Fock
variable {k : ℕ}

/-- The actual ordered product of semicircular Fock operators. -/
def wordOperator (w : List (Fin k)) : Operator k := (w.map semicircular).prod

@[simp] theorem wordOperator_nil : wordOperator ([] : List (Fin k)) = 1 := rfl
@[simp] theorem wordOperator_cons (r : Fin k) (w : List (Fin k)) :
    wordOperator (r :: w) = semicircular r * wordOperator w := rfl

/-- All marked-letter decompositions `word = prefix ++ letter :: suffix`. -/
def wordSplits {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | r :: w => ([], r, w) :: (wordSplits w).map (fun t => (r :: t.1, t.2.1, t.2.2))

private theorem mul_list_sum (A : Operator k) (l : List (Operator k)) :
    A * l.sum = (l.map (fun B => A * B)).sum :=
  map_list_sum (AddMonoidHom.mulLeft A) l

/-- The concrete operator commutator expansion. -/
def cutOperator (r : Fin k) (w : List (Fin k)) : Operator k :=
  ((wordSplits w).map (fun t => if r = t.2.1 then
    wordOperator t.1 * vacuumProjection * wordOperator t.2.2 else 0)).sum

@[simp] theorem cutOperator_nil (r : Fin k) : cutOperator r [] = 0 := rfl

theorem cutOperator_cons (r s : Fin k) (w : List (Fin k)) :
    cutOperator r (s :: w) =
      (if r = s then vacuumProjection * wordOperator w else 0) +
        semicircular s * cutOperator r w := by
  simp only [cutOperator, wordSplits, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def, wordOperator_nil, one_mul, wordOperator_cons, mul_list_sum]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  split_ifs <;> simp [mul_assoc]

/-- Free differentiation is an exact commutator identity on every word. -/
theorem rightAnnihilation_mul_wordOperator (r : Fin k) (w : List (Fin k)) :
    rightAnnihilation r * wordOperator w =
      wordOperator w * rightAnnihilation r + cutOperator r w := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [wordOperator_cons, cutOperator_cons, ← mul_assoc,
      rightAnnihilation_mul_semicircular, add_mul, mul_assoc, ih, mul_add]
    by_cases hrs : r = s <;> simp [hrs, mul_assoc] <;> abel

/-- Vacuum moments of the explicitly constructed noncommutative random variables. -/
def wordMoment (w : List (Fin k)) : ℂ := expectation (wordOperator w)

@[simp] theorem wordMoment_nil : wordMoment ([] : List (Fin k)) = 1 := expectation_one

/-- The free semicircular integration-by-parts recursion.  Each occurrence of
`r` is removed, and the expectations of the two resulting pieces multiply. -/
theorem wordMoment_cons (r : Fin k) (w : List (Fin k)) :
    wordMoment (r :: w) = ((wordSplits w).map (fun t =>
      if r = t.2.1 then wordMoment t.1 * wordMoment t.2.2 else 0)).sum := by
  have h := congrArg expectation (rightAnnihilation_mul_wordOperator r w)
  rw [map_add, expectation_mul_rightAnnihilation, zero_add,
    expectation_rightAnnihilation_mul] at h
  change wordMoment (r :: w) = _ at h
  rw [h, cutOperator, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hrt : r = t.2.1 <;>
    simp only [Function.comp_apply, hrt, ite_true, ite_false, map_zero,
      wordMoment, expectation_vacuum_sandwich]

end PolynomialWigner.Fock
