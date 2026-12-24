import PolynomialWigner.JetMonomials
import PolynomialWigner.ActualMomentJets

/-! The actual high-moment observable has a finite derivative allocation expansion. -/
noncomputable section
namespace PolynomialWigner
namespace JetMonomial
variable {ι : Type*}

@[simp] theorem eval_append (J : ι → BivariateSmoothJet) (x y : ℝ) (a b : JetMonomial ι) :
    eval J x y (a++b) = eval J x y a*eval J x y b := by
  simp only [eval,List.map_append,List.prod_append]

@[simp] theorem order_append (a b : JetMonomial ι) : order (a++b) = order a+order b := by
  induction a with
  | nil => simp only [List.nil_append,order,zero_add]
  | cons f a ih => simp only [List.cons_append,order,ih]; omega

/-- The unique coefficient factor is distinguished from the scalar traces. -/
def coefficientCount (l : JetMonomial (Option ι)) : ℕ :=
  (l.map JetFactor.label).countP Option.isNone

@[simp] theorem coefficientCount_append (a b : JetMonomial (Option ι)) :
    coefficientCount (a++b) = coefficientCount a+coefficientCount b := by
  simp only [coefficientCount,List.map_append,List.countP_append]

end JetMonomial

namespace JetPolynomial
variable {ι : Type*}

def constant (c : ℂ) : JetPolynomial ι := [(c,[])]
def atom (i : ι) (starred : Bool) : JetPolynomial ι := [(1,[⟨i,(0,0),starred⟩])]
def mul (P Q : JetPolynomial ι) : JetPolynomial ι :=
  P.flatMap (fun p => Q.map (fun q => (p.1*q.1,p.2++q.2)))
def power (P : JetPolynomial ι) : ℕ → JetPolynomial ι
  | 0 => constant 1
  | n+1 => mul P (power P n)
def sum : List (JetPolynomial ι) → JetPolynomial ι
  | [] => []
  | P::l => P++sum l

@[simp] theorem eval_constant (J : ι → BivariateSmoothJet) (x y : ℝ) (c : ℂ) :
    eval J x y (constant c) = c := by simp [eval,constant,JetMonomial.eval]

@[simp] theorem eval_atom (J : ι → BivariateSmoothJet) (x y : ℝ) (i : ι) (b : Bool) :
    eval J x y (atom i b) = if b then star ((J i).value (0,0) x y) else (J i).value (0,0) x y := by
  simp [eval,atom,JetMonomial.eval,JetFactor.eval]

@[simp] theorem eval_append (J : ι → BivariateSmoothJet) (x y : ℝ) (P Q : JetPolynomial ι) :
    eval J x y (P++Q) = eval J x y P+eval J x y Q := by
  simp only [eval,List.map_append,List.sum_append]

@[simp] theorem eval_mul (J : ι → BivariateSmoothJet) (x y : ℝ) (P Q : JetPolynomial ι) :
    eval J x y (mul P Q) = eval J x y P*eval J x y Q := by
  induction P with
  | nil => simp [mul,eval]
  | cons p P ih =>
    simp only [mul,List.flatMap_cons,eval_append,ih]
    change eval J x y (List.map (fun q => (p.1*q.1,p.2++q.2)) Q)+
      eval J x y (mul P Q) = _
    rw [ih]
    simp only [eval,List.map_map,Function.comp_def,JetMonomial.eval_append,List.map_cons,List.sum_cons]
    have hh : (List.map (fun q : ℂ × JetMonomial ι => (p.1*q.1)*(JetMonomial.eval J x y p.2*JetMonomial.eval J x y q.2)) Q).sum =
        (p.1*JetMonomial.eval J x y p.2)*(List.map (fun q => q.1*JetMonomial.eval J x y q.2) Q).sum := by
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      ring
    rw [hh]
    ring

@[simp] theorem eval_power (J : ι → BivariateSmoothJet) (x y : ℝ) (P : JetPolynomial ι) (m : ℕ) :
    eval J x y (power P m) = eval J x y P^m := by
  induction m with
  | zero => simp [power]
  | succ m ih => simp only [power,eval_mul,ih,pow_succ'];

@[simp] theorem eval_sum (J : ι → BivariateSmoothJet) (x y : ℝ) (l : List (JetPolynomial ι)) :
    eval J x y (sum l) = (l.map (eval J x y)).sum := by
  induction l with
  | nil => simp [sum,eval]
  | cons P l ih => simp only [sum,eval_append,List.map_cons,List.sum_cons,ih]

def traceMoment (i : ι) (l : List ι) (m : ℕ) : JetPolynomial ι :=
  mul (atom i true) (power ((constant 1)++sum (l.map (fun j => mul (atom j false) (atom j true)))) m)

def coefficientMoment (i : ι) (l : List ι) (m : ℕ) : JetPolynomial (Option ι) :=
  mul (atom none false) (traceMoment (some i) (l.map some) m)

theorem eval_traceMoment (J : ι → BivariateSmoothJet) (x y : ℝ) (i : ι) (l : List ι) (m : ℕ) :
    eval J x y (traceMoment i l m) = star ((J i).value (0,0) x y)*
      (1+((l.map (fun j => ‖(J j).value (0,0) x y‖^2)).sum : ℝ) : ℂ)^m := by
  simp only [traceMoment,eval_mul,eval_atom,eval_power,eval_append,eval_constant,eval_sum,List.map_map,
    Function.comp_def,Bool.false_eq_true,if_false,if_true,Complex.star_def,Complex.mul_conj']
  have he : (l.map (fun j => (‖(J j).value (0,0) x y‖^2 : ℂ))).sum =
      ((l.map (fun j => ‖(J j).value (0,0) x y‖^2)).sum : ℝ) := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_pow,ih]
  rw [he]

/-- Initial factors have derivative order zero, bounded degree, and a
prescribed number of coefficient labels. -/
def WellFormed (P : JetPolynomial (Option ι)) (degree coefficients : ℕ) : Prop :=
  ∀ t ∈ P, JetMonomial.order t.2 = 0 ∧ t.2.length ≤ degree ∧ JetMonomial.coefficientCount t.2 = coefficients

theorem wellFormed_constant (c : ℂ) : WellFormed (constant c : JetPolynomial (Option ι)) 0 0 := by
  intro t ht
  simp only [constant,List.mem_singleton] at ht
  subst t
  simp [JetMonomial.order,JetMonomial.coefficientCount]

theorem wellFormed_atom (i : ι) (b : Bool) : WellFormed (atom (some i) b) 1 0 := by
  intro t ht
  simp only [atom,List.mem_singleton] at ht
  subst t
  simp [JetMonomial.order,JetFactor.totalOrder,JetMonomial.coefficientCount]

theorem WellFormed.append {P Q : JetPolynomial (Option ι)} {n m c : ℕ}
    (hP : WellFormed P n c) (hQ : WellFormed Q m c) : WellFormed (P++Q) (max n m) c := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨ho,hl,hc⟩ := hP t h
    exact ⟨ho,hl.trans (le_max_left _ _),hc⟩
  · obtain ⟨ho,hl,hc⟩ := hQ t h
    exact ⟨ho,hl.trans (le_max_right _ _),hc⟩

theorem WellFormed.mul {P Q : JetPolynomial (Option ι)} {n m c d : ℕ}
    (hP : WellFormed P n c) (hQ : WellFormed Q m d) : WellFormed (mul P Q) (n+m) (c+d) := by
  intro t ht
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  obtain ⟨ho,hln,hc⟩ := hP p hp
  obtain ⟨ho',hlm,hd⟩ := hQ q hq
  exact ⟨by simp [ho,ho'],by simpa only [List.length_append] using Nat.add_le_add hln hlm,by simp [hc,hd]⟩

theorem WellFormed.power {P : JetPolynomial (Option ι)} {n : ℕ}
    (hP : WellFormed P n 0) (m : ℕ) : WellFormed (power P m) (m*n) 0 := by
  induction m with
  | zero => simpa only [power,Nat.zero_mul] using (wellFormed_constant (ι := ι) 1)
  | succ m ih => simpa only [power,Nat.succ_mul,zero_add,Nat.add_comm] using hP.mul ih

theorem wellFormed_traceSquareSum (l : List ι) :
    WellFormed (sum (l.map (fun j => mul (atom (some j) false) (atom (some j) true)))) 2 0 := by
  induction l with
  | nil => intro t ht; simp only [List.map_nil,sum,List.not_mem_nil] at ht
  | cons j l ih =>
    have hh := (wellFormed_atom j false).mul (wellFormed_atom j true)
    simpa only [List.map_cons,sum,show max (1+1) 2 = 2 by rfl] using hh.append ih

/-- Exactly one coefficient and at most `2m+1` scalar trace factors occur
before any derivatives are distributed. -/
theorem wellFormed_coefficientMoment (i : ι) (l : List ι) (m : ℕ) :
    WellFormed (coefficientMoment i l m) (2*m+2) 1 := by
  have hΦ : WellFormed (atom (none : Option ι) false) 1 1 := by
    intro t ht
    simp only [atom,List.mem_singleton] at ht
    subst t
    simp [JetMonomial.order,JetFactor.totalOrder,JetMonomial.coefficientCount]
  have hs := (wellFormed_constant (ι := ι) 1).append (wellFormed_traceSquareSum l)
  have hpow := hs.power m
  have htest := (wellFormed_atom i true).mul hpow
  have hh := hΦ.mul htest
  simpa only [coefficientMoment,traceMoment,List.map_map,Function.comp_def,
    show max 0 2 = 2 by rfl,Nat.mul_comm m 2,Nat.add_assoc,zero_add,Nat.add_zero,
    show 1+(1+2*m)=2*m+2 by omega] using hh

/-- Every genuine differentiated high-moment monomial has the exact total
cumulant order and a unique coefficient factor. -/
theorem coefficientMoment_mixed_allocation (i : ι) (l : List ι) (m : ℕ) (q : ℕ × ℕ)
    (t : ℂ × JetMonomial (Option ι)) (ht : t ∈ mixed (coefficientMoment i l m) q) :
    JetMonomial.order t.2 = q.1+q.2 ∧ t.2.length ≤ 2*m+2 ∧ JetMonomial.coefficientCount t.2 = 1 := by
  obtain ⟨s,hs,hc,hl,ho⟩ := mem_mixed q ht
  obtain ⟨hs0,hslen,hsc⟩ := wellFormed_coefficientMoment i l m s hs
  have hlen : t.2.length = s.2.length := by simpa only [List.length_map] using congrArg List.length hl
  exact ⟨by omega,hlen ▸ hslen,by simpa only [JetMonomial.coefficientCount,hl] using hsc⟩

end JetPolynomial
end PolynomialWigner
