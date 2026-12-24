import PolynomialWigner.HighMomentMonomials

/-! Dimension-independent constants in finite high-moment derivative expansions. -/
noncomputable section
namespace PolynomialWigner
namespace JetMonomial
variable {ι : Type*}

@[simp] theorem length_differentiate (b : Bool) (l : JetMonomial ι) :
    (differentiate b l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [differentiate,List.length_cons,List.length_map,ih]

end JetMonomial
namespace JetPolynomial
variable {ι : Type*}

/-- Sum of absolute coefficients, counting repeated Leibniz monomials. -/
def mass (P : JetPolynomial ι) : ℝ := (P.map (fun t => ‖t.1‖)).sum

theorem mass_nonneg (P : JetPolynomial ι) : 0 ≤ mass P :=
  List.sum_nonneg (fun t ht => by obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht; exact norm_nonneg _)

@[simp] theorem mass_append (P Q : JetPolynomial ι) : mass (P++Q) = mass P+mass Q := by
  simp only [mass,List.map_append,List.sum_append]

@[simp] theorem mass_constant (c : ℂ) : mass (constant c : JetPolynomial ι) = ‖c‖ := by simp [mass,constant]
@[simp] theorem mass_atom (i : ι) (b : Bool) : mass (atom i b) = 1 := by simp [mass,atom]

theorem mass_mul (P Q : JetPolynomial ι) : mass (mul P Q) = mass P*mass Q := by
  induction P with
  | nil => simp [mul,mass]
  | cons p P ih =>
    simp only [mul,List.flatMap_cons,mass_append]
    change mass (List.map (fun q => (p.1*q.1,p.2++q.2)) Q)+mass (mul P Q) = _
    rw [ih]
    simp only [mass,List.map_map,Function.comp_def,norm_mul,List.sum_map_mul_left,List.map_cons,List.sum_cons]
    ring

theorem mass_power (P : JetPolynomial ι) (m : ℕ) : mass (power P m) = mass P^m := by
  induction m with
  | zero => simp [power]
  | succ m ih => simp only [power,mass_mul,ih,pow_succ']

theorem mass_sum (l : List (JetPolynomial ι)) : mass (sum l) = (l.map mass).sum := by
  induction l with
  | nil => simp [sum,mass]
  | cons P l ih => simp only [sum,mass_append,List.map_cons,List.sum_cons,ih]

/-- The undifferentiated high-moment polynomial has a fixed coefficient
mass depending only on the number of trace observables and moment order. -/
theorem mass_coefficientMoment (i : ι) (l : List ι) (m : ℕ) :
    mass (coefficientMoment i l m) = (1+(l.length : ℝ))^m := by
  simp only [coefficientMoment,traceMoment,mass_mul,mass_atom,one_mul,mass_power,mass_append,
    mass_constant,norm_one,mass_sum,List.map_map,Function.comp_def]
  simp only [mass_mul,mass_atom,one_mul,List.map_const',List.sum_replicate,List.length_map,nsmul_eq_mul,mul_one]

/-- The exact coefficient mass after one product-rule differentiation. -/
theorem mass_differentiate (P : JetPolynomial ι) (b : Bool) :
    mass (differentiate b P) = (P.map (fun t => ‖t.1‖*(t.2.length : ℝ))).sum := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rcases p with ⟨c,l⟩
    rw [differentiate,mass_append,ih]
    simp only [mass,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons,List.map_const',List.sum_replicate,JetMonomial.length_differentiate,nsmul_eq_mul]
    congr 1
    ring

/-- One derivative costs at most the original number of factors. -/
theorem mass_differentiate_le (P : JetPolynomial ι) (b : Bool) (D : ℕ)
    (hD : ∀ t ∈ P, t.2.length ≤ D) : mass (differentiate b P) ≤ (D : ℝ)*mass P := by
  rw [mass_differentiate,mass,← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro t ht
  have hd : (t.2.length : ℝ) ≤ D := by exact_mod_cast hD t ht
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hd (norm_nonneg t.1)

/-- Derivatives preserve the degree bound term by term. -/
theorem degree_iterate_le (P : JetPolynomial ι) (b : Bool) (m D : ℕ)
    (hD : ∀ t ∈ P, t.2.length ≤ D) : ∀ t ∈ (differentiate b)^[m] P, t.2.length ≤ D := by
  intro t ht
  obtain ⟨s,hs,hc,hl,ho⟩ := mem_iterate b m ht
  have hh := congrArg List.length hl
  simp only [List.length_map] at hh
  exact hh ▸ hD s hs

/-- Every repeated derivative has a polynomially controlled finite
combinatorial constant, with no dependence on matrix size. -/
theorem mass_iterate_le (P : JetPolynomial ι) (b : Bool) (m D : ℕ)
    (hD : ∀ t ∈ P, t.2.length ≤ D) :
    mass ((differentiate b)^[m] P) ≤ (D : ℝ)^m*mass P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    apply (mass_differentiate_le _ b D (degree_iterate_le P b m D hD)).trans
    apply (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg D)).trans_eq
    rw [pow_succ']
    ring

/-- Explicit uniform coefficient mass of every mixed high-moment
polynomial: `(2m+2)^(q₁+q₂) * (1+#traces)^m`. -/
theorem mass_mixed_coefficientMoment_le (i : ι) (l : List ι) (m : ℕ) (q : ℕ × ℕ) :
    mass (mixed (coefficientMoment i l m) q) ≤
      ((2*m+2 : ℕ) : ℝ)^(q.1+q.2)*(1+(l.length : ℝ))^m := by
  have hD : ∀ t ∈ coefficientMoment i l m, t.2.length ≤ 2*m+2 :=
    fun t ht => (wellFormed_coefficientMoment i l m t ht).2.1
  apply (mass_iterate_le ((differentiate true)^[q.2] (coefficientMoment i l m)) false q.1 (2*m+2)
    (degree_iterate_le _ true q.2 _ hD)).trans
  apply (mul_le_mul_of_nonneg_left (mass_iterate_le _ true q.2 _ hD) (by positivity)).trans_eq
  rw [mass_coefficientMoment,pow_add]
  ring

end JetPolynomial
end PolynomialWigner
