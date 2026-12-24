import PolynomialWigner.EntryResolventJets
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Finite monomial expansions of genuine mixed jets

Every derivative is a finite sum of labeled monomials. The labels and
number of original factors remain unchanged, while the sum of derivative
orders increases by exactly one at each step. This is the allocation
identity used to distinguish the three cumulant cases.
-/
noncomputable section
namespace PolynomialWigner

/-- A labeled scalar jet factor, possibly complex conjugated. -/
structure JetFactor (ι : Type*) where
  label : ι
  order : ℕ × ℕ
  conjugated : Bool

namespace JetFactor
variable {ι : Type*}

def eval (J : ι → BivariateSmoothJet) (x y : ℝ) (a : JetFactor ι) : ℂ :=
  if a.conjugated then star ((J a.label).value a.order x y) else (J a.label).value a.order x y

def bump (b : Bool) (a : JetFactor ι) : JetFactor ι :=
  ⟨a.label,if b then (a.order.1,a.order.2+1) else (a.order.1+1,a.order.2),a.conjugated⟩

def totalOrder (a : JetFactor ι) : ℕ := a.order.1+a.order.2

@[simp] theorem label_bump (b : Bool) (a : JetFactor ι) : (bump b a).label = a.label := rfl

@[simp] theorem totalOrder_bump (b : Bool) (a : JetFactor ι) : totalOrder (bump b a) = totalOrder a+1 := by
  cases b <;> simp only [bump,totalOrder,Bool.false_eq_true,if_false,if_true] <;> omega

theorem hasDerivAt_x (J : ι → BivariateSmoothJet) (a : JetFactor ι) (x y : ℝ) :
    HasDerivAt (fun t => a.eval J t y) ((bump false a).eval J x y) x := by
  cases h : a.conjugated
  · simpa only [eval,h,bump,Bool.false_eq_true,if_false] using (J a.label).deriv_x a.order x y
  · simpa only [eval,h,bump,Bool.false_eq_true,if_false,if_true] using
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x ((J a.label).deriv_x a.order x y)

theorem hasDerivAt_y (J : ι → BivariateSmoothJet) (a : JetFactor ι) (x y : ℝ) :
    HasDerivAt (fun t => a.eval J x t) ((bump true a).eval J x y) y := by
  cases h : a.conjugated
  · simpa only [eval,h,bump,Bool.false_eq_true,if_false,if_true] using (J a.label).deriv_y a.order x y
  · simpa only [eval,h,bump,if_true] using
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y ((J a.label).deriv_y a.order x y)

end JetFactor

abbrev JetMonomial (ι : Type*) := List (JetFactor ι)
abbrev JetPolynomial (ι : Type*) := List (ℂ × JetMonomial ι)

namespace JetMonomial
variable {ι : Type*}

def eval (J : ι → BivariateSmoothJet) (x y : ℝ) (l : JetMonomial ι) : ℂ :=
  (l.map (JetFactor.eval J x y)).prod

def order : JetMonomial ι → ℕ
  | [] => 0
  | a :: l => a.totalOrder+order l

def differentiate (b : Bool) : JetMonomial ι → List (JetMonomial ι)
  | [] => []
  | a :: l => (JetFactor.bump b a :: l) :: ((differentiate b l).map (a :: ·))

/-- A differentiated monomial preserves every factor label and allocates
exactly one extra derivative among those factors. -/
theorem mem_differentiate {l m : JetMonomial ι} (b : Bool) (h : m ∈ differentiate b l) :
    m.map JetFactor.label = l.map JetFactor.label ∧ order m = order l+1 := by
  induction l generalizing m with
  | nil => simp only [differentiate,List.not_mem_nil] at h
  | cons a l ih =>
    simp only [differentiate,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨m,hm,rfl⟩
    · constructor
      · simp only [List.map_cons,JetFactor.label_bump]
      · simp only [order,JetFactor.totalOrder_bump]; omega
    · obtain ⟨hl,ho⟩ := ih hm
      constructor
      · simp only [List.map_cons,hl]
      · simp only [order,ho]; omega

/-- The finite Leibniz expansion is the ordinary derivative of the actual
product of certified scalar jets. -/
theorem hasDerivAt_eval_x (J : ι → BivariateSmoothJet) (l : JetMonomial ι) (x y : ℝ) :
    HasDerivAt (fun t => eval J t y l) (((differentiate false l).map (eval J x y)).sum) x := by
  induction l with
  | nil => simpa only [eval,List.map_nil,List.prod_nil,differentiate,List.sum_nil] using hasDerivAt_const x (1 : ℂ)
  | cons a l ih =>
    convert (a.hasDerivAt_x J x y).mul ih using 1 <;>
      simp only [differentiate,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
        eval,List.map_cons,List.prod_cons,List.sum_map_mul_left] <;> rfl

theorem hasDerivAt_eval_y (J : ι → BivariateSmoothJet) (l : JetMonomial ι) (x y : ℝ) :
    HasDerivAt (fun t => eval J x t l) (((differentiate true l).map (eval J x y)).sum) y := by
  induction l with
  | nil => simpa only [eval,List.map_nil,List.prod_nil,differentiate,List.sum_nil] using hasDerivAt_const y (1 : ℂ)
  | cons a l ih =>
    convert (a.hasDerivAt_y J x y).mul ih using 1 <;>
      simp only [differentiate,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
        eval,List.map_cons,List.prod_cons,List.sum_map_mul_left] <;> rfl

end JetMonomial

namespace JetPolynomial
variable {ι : Type*}

def eval (J : ι → BivariateSmoothJet) (x y : ℝ) (P : JetPolynomial ι) : ℂ :=
  (P.map (fun t => t.1*JetMonomial.eval J x y t.2)).sum

def differentiate (b : Bool) : JetPolynomial ι → JetPolynomial ι
  | [] => []
  | (c,l) :: P => ((JetMonomial.differentiate b l).map (c,·)) ++ differentiate b P

/-- Each differentiated term comes from an actual original monomial,
retaining its coefficient and all its factor labels. -/
theorem mem_differentiate {P : JetPolynomial ι} {t : ℂ × JetMonomial ι} (b : Bool)
    (h : t ∈ differentiate b P) :
    ∃ s ∈ P, t.1 = s.1 ∧ t.2.map JetFactor.label = s.2.map JetFactor.label ∧
      JetMonomial.order t.2 = JetMonomial.order s.2+1 := by
  induction P with
  | nil => simp only [differentiate,List.not_mem_nil] at h
  | cons s P ih =>
    rcases s with ⟨c,l⟩
    simp only [differentiate,List.mem_append,List.mem_map] at h
    rcases h with ⟨m,hm,rfl⟩ | h
    · obtain ⟨hl,ho⟩ := JetMonomial.mem_differentiate b hm
      exact ⟨(c,l),List.mem_cons_self,rfl,hl,ho⟩
    · obtain ⟨s,hs,hc,hl,ho⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs,hc,hl,ho⟩

theorem mem_iterate {P : JetPolynomial ι} {t : ℂ × JetMonomial ι} (b : Bool) (m : ℕ)
    (h : t ∈ (differentiate b)^[m] P) :
    ∃ s ∈ P, t.1 = s.1 ∧ t.2.map JetFactor.label = s.2.map JetFactor.label ∧
      JetMonomial.order t.2 = JetMonomial.order s.2+m := by
  induction m generalizing t with
  | zero => exact ⟨t,h,rfl,rfl,by omega⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨u,hu,hc,hl,ho⟩ := mem_differentiate b h
    obtain ⟨s,hs,hc',hl',ho'⟩ := ih hu
    exact ⟨s,hs,hc.trans hc',hl.trans hl',by omega⟩

def mixed (P : JetPolynomial ι) (q : ℕ × ℕ) : JetPolynomial ι :=
  (differentiate false)^[q.1] ((differentiate true)^[q.2] P)

/-- The exact derivative-allocation identity `a + m₁ + ... + mⱼ = ℓ`
for every term of the genuine mixed derivative polynomial. -/
theorem mem_mixed {P : JetPolynomial ι} {t : ℂ × JetMonomial ι} (q : ℕ × ℕ)
    (h : t ∈ mixed P q) :
    ∃ s ∈ P, t.1 = s.1 ∧ t.2.map JetFactor.label = s.2.map JetFactor.label ∧
      JetMonomial.order t.2 = JetMonomial.order s.2+q.1+q.2 := by
  obtain ⟨u,hu,hc,hl,ho⟩ := mem_iterate false q.1 h
  obtain ⟨s,hs,hc',hl',ho'⟩ := mem_iterate true q.2 hu
  exact ⟨s,hs,hc.trans hc',hl.trans hl',by omega⟩

theorem hasDerivAt_eval_x (J : ι → BivariateSmoothJet) (P : JetPolynomial ι) (x y : ℝ) :
    HasDerivAt (fun t => eval J t y P) (eval J x y (differentiate false P)) x := by
  induction P with
  | nil => simpa only [eval,List.map_nil,List.sum_nil,differentiate] using hasDerivAt_const x (0 : ℂ)
  | cons s P ih =>
    rcases s with ⟨c,l⟩
    convert ((JetMonomial.hasDerivAt_eval_x J l x y).const_mul c).add ih using 1 <;>
      simp only [eval,List.map_cons,List.sum_cons,differentiate,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.sum_map_mul_left]

theorem hasDerivAt_eval_y (J : ι → BivariateSmoothJet) (P : JetPolynomial ι) (x y : ℝ) :
    HasDerivAt (fun t => eval J x t P) (eval J x y (differentiate true P)) y := by
  induction P with
  | nil => simpa only [eval,List.map_nil,List.sum_nil,differentiate] using hasDerivAt_const y (0 : ℂ)
  | cons s P ih =>
    rcases s with ⟨c,l⟩
    convert ((JetMonomial.hasDerivAt_eval_y J l x y).const_mul c).add ih using 1 <;>
      simp only [eval,List.map_cons,List.sum_cons,differentiate,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.sum_map_mul_left]

/-- Uniqueness of derivatives makes the finite expansion valid for any
certified smooth jet with the prescribed polynomial zeroth value. -/
theorem jet_eq_mixed (J : ι → BivariateSmoothJet) (P : JetPolynomial ι) (F : BivariateSmoothJet)
    (hzero : ∀ x y, F.value (0,0) x y = eval J x y P) (q : ℕ × ℕ) (x y : ℝ) :
    F.value q x y = eval J x y (mixed P q) := by
  have hbase (b : ℕ) : ∀ x y, F.value (0,b) x y = eval J x y ((differentiate true)^[b] P) := by
    induction b with
    | zero => exact hzero
    | succ b ih =>
      intro x y
      have hd := F.deriv_y (0,b) x y
      rw [show (fun t => F.value (0,b) x t) = (fun t => eval J x t ((differentiate true)^[b] P)) from funext (ih x)] at hd
      simpa only [Function.iterate_succ_apply'] using hd.unique (hasDerivAt_eval_y J _ x y)
  rcases q with ⟨a,b⟩
  induction a generalizing x y with
  | zero => exact hbase b x y
  | succ a ih =>
    have hd := F.deriv_x (a,b) x y
    rw [show (fun t => F.value (a,b) t y) = (fun t => eval J t y (mixed P (a,b))) from funext (fun t => ih t y)] at hd
    simpa only [mixed,Function.iterate_succ_apply'] using hd.unique (hasDerivAt_eval_x J _ x y)

end JetPolynomial
end PolynomialWigner
