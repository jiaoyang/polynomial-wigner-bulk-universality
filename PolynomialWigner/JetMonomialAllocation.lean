import PolynomialWigner.HighMomentMonomials
import Mathlib.Algebra.BigOperators.Fin

/-! Exact extraction of the unique coefficient and differentiated scalar factors. -/
noncomputable section
namespace PolynomialWigner
namespace JetMonomial
variable {ι : Type*}

@[simp] theorem coefficientCount_cons (a : JetFactor (Option ι)) (l : JetMonomial (Option ι)) :
    coefficientCount (a::l) = (if a.label.isNone then 1 else 0)+coefficientCount l := by
  simp only [coefficientCount,List.map_cons,List.countP_cons]
  split <;> omega

/-- A monomial with no coefficient label consists entirely of trace labels. -/
theorem no_coefficient_of_count_zero (l : JetMonomial (Option ι)) (h : coefficientCount l = 0) :
    ∀ a ∈ l, a.label ≠ none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := coefficientCount_cons a l
    rw [h] at hh
    have ha : a.label ≠ none := by
      intro he
      simp only [he,Option.isNone_none,if_true] at hh
      omega
    have hl : coefficientCount l = 0 := by omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih hl b hb

/-- The unique coefficient can be brought to the front without changing
any scalar product, derivative allocation, or number of factors. -/
theorem split_coefficient (l : JetMonomial (Option ι)) (h : coefficientCount l = 1) :
    ∃ a r, a.label = none ∧ (∀ b ∈ r, b.label ≠ none) ∧
      l.length = r.length+1 ∧ order l = a.totalOrder+order r ∧
      ∀ f : JetFactor (Option ι) → ℂ, (l.map f).prod = f a*(r.map f).prod := by
  induction l with
  | nil => simp [coefficientCount] at h
  | cons a l ih =>
    by_cases ha : a.label = none
    · have hl : coefficientCount l = 0 := by
        simpa only [coefficientCount_cons,ha,Option.isNone_none,if_true,Nat.add_eq_left] using h
      refine ⟨a,l,ha,no_coefficient_of_count_zero l hl,by simp, rfl,?_⟩
      intro f
      simp only [List.map_cons,List.prod_cons]
    · have hb : a.label.isNone = false := by cases he : a.label <;> simp_all
      have hl : coefficientCount l = 1 := by simpa only [coefficientCount_cons,hb,Bool.false_eq_true,if_false,zero_add] using h
      obtain ⟨c,r,hc,hr,hlen,hord,hprod⟩ := ih hl
      refine ⟨c,a::r,hc,?_,?_,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hr b hb
      · simp only [List.length_cons,hlen]
      · simp only [order,hord]; omega
      · intro f
        simp only [List.map_cons,List.prod_cons,hprod f,mul_left_comm]

/-- The coefficient extraction also preserves the complete list of factors
as a permutation, so every subsequent bound applies to original atoms. -/
theorem exists_coefficient_perm (l : JetMonomial (Option ι)) (h : coefficientCount l = 1) :
    ∃ a r, l.Perm (a::r) ∧ a.label = none ∧ (∀ b ∈ r, b.label ≠ none) := by
  induction l with
  | nil => simp [coefficientCount] at h
  | cons a l ih =>
    by_cases ha : a.label = none
    · have hl : coefficientCount l = 0 := by
        simpa only [coefficientCount_cons,ha,Option.isNone_none,if_true,Nat.add_eq_left] using h
      exact ⟨a,l,List.Perm.refl _,ha,no_coefficient_of_count_zero l hl⟩
    · have hb : a.label.isNone = false := by cases he : a.label <;> simp_all
      have hl : coefficientCount l = 1 := by
        simpa only [coefficientCount_cons,hb,Bool.false_eq_true,if_false,zero_add] using h
      obtain ⟨c,r,hperm,hc,hr⟩ := ih hl
      refine ⟨c,a::r,(List.Perm.cons a hperm).trans (List.Perm.swap _ _ _),hc,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hr b hb

theorem order_eq_sum (l : JetMonomial ι) : order l = (l.map JetFactor.totalOrder).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [order,List.map_cons,List.sum_cons,ih]

theorem order_eq_of_perm {l r : JetMonomial ι} (h : l.Perm r) : order l = order r := by
  simp only [order_eq_sum]
  exact (h.map JetFactor.totalOrder).sum_eq

/-- Separate scalar factors carrying a positive derivative order. -/
def differentiated (l : JetMonomial ι) : JetMonomial ι := l.filter (fun a => 0 < a.totalOrder)
def undifferentiated (l : JetMonomial ι) : JetMonomial ι := l.filter (fun a => a.totalOrder = 0)

@[simp] theorem mem_differentiated (l : JetMonomial ι) (a : JetFactor ι) :
    a ∈ differentiated l ↔ a ∈ l ∧ 0 < a.totalOrder := by simp [differentiated]

@[simp] theorem mem_undifferentiated (l : JetMonomial ι) (a : JetFactor ι) :
    a ∈ undifferentiated l ↔ a ∈ l ∧ a.totalOrder = 0 := by simp [undifferentiated]

/-- Extracting all undifferentiated factors is an exact scalar product identity. -/
theorem product_split (l : JetMonomial ι) (f : JetFactor ι → ℂ) :
    (l.map f).prod = ((differentiated l).map f).prod*((undifferentiated l).map f).prod := by
  have hh := List.prod_map_filter_mul_prod_map_filter_not (fun a : JetFactor ι => 0 < a.totalOrder) f l
  simpa only [Nat.not_lt,nonpos_iff_eq_zero,differentiated,undifferentiated] using hh.symm

theorem length_split (l : JetMonomial ι) : l.length = (differentiated l).length+(undifferentiated l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.totalOrder = 0
    · simp only [differentiated,undifferentiated,List.filter_cons,ha,lt_self_iff_false,
        decide_false,Bool.false_eq_true,if_false,decide_true,if_true,List.length_cons] at ih ⊢
      omega
    · have hp : 0 < a.totalOrder := Nat.pos_of_ne_zero ha
      simp only [differentiated,undifferentiated,List.filter_cons,ha,hp,decide_false,
        Bool.false_eq_true,if_false,decide_true,if_true,List.length_cons] at ih ⊢
      omega

/-- Undifferentiated factors carry no part of the cumulant's derivative order. -/
theorem order_differentiated (l : JetMonomial ι) : order (differentiated l) = order l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.totalOrder = 0
    · simp only [differentiated,List.filter_cons,ha,lt_self_iff_false,decide_false,
        Bool.false_eq_true,if_false,order,zero_add] at ih ⊢
      exact ih
    · have hp : 0 < a.totalOrder := Nat.pos_of_ne_zero ha
      simp only [differentiated,List.filter_cons,hp,decide_true,if_true,order] at ih ⊢
      rw [ih]

/-- Each positive-order factor consumes at least one derivative. -/
theorem length_le_order_of_positive (l : JetMonomial ι)
    (h : ∀ a ∈ l, 0 < a.totalOrder) : l.length ≤ order l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons,order]
    omega

/-- Undifferentiated scalar factors have a uniform power bound, and may
be factored out of the physical entry sum. -/
theorem norm_product_le_power (l : JetMonomial ι) (f : JetFactor ι → ℂ) (Z : ℝ)
    (hZ : 0 ≤ Z) (hf : ∀ a ∈ l, ‖f a‖ ≤ Z) : ‖(l.map f).prod‖ ≤ Z^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hf a List.mem_cons_self)
      (ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))) (norm_nonneg _) hZ

end JetMonomial
end PolynomialWigner
