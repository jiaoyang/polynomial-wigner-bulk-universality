import PolynomialWigner.JetPolynomialMass

/-! Exact product differentiation preserves a distinguished small factor. -/
noncomputable section
namespace PolynomialWigner
namespace BivariateSmoothJet

theorem value_eq_of_zero_eq (F G : BivariateSmoothJet)
    (h : ∀ x y,F.value (0,0) x y=G.value (0,0) x y) (q : ℕ×ℕ) (x y : ℝ) :
    F.value q x y=G.value q x y := by
  have hy (n : ℕ) : ∀ x y,F.value (0,n) x y=G.value (0,n) x y := by
    intro x y
    have he : (fun t=>F.value (0,0) x t)=(fun t=>G.value (0,0) x t) := funext (h x)
    have hh := congrArg (fun f : ℝ → ℂ=>iteratedDeriv n f y) he
    simpa only [F.iterated_y,G.iterated_y,Nat.zero_add] using hh
  rcases q with ⟨a,b⟩
  have he : (fun t=>F.value (0,b) t y)=(fun t=>G.value (0,b) t y) := funext (fun t=>hy b t y)
  have hh := congrArg (fun f : ℝ → ℂ=>iteratedDeriv a f x) he
  simpa only [F.iterated_x,G.iterated_x,Nat.zero_add] using hh

def affine (F : BivariateSmoothJet) (c v : ℂ) : BivariateSmoothJet where
  value q x y := c*F.value q x y+if q=(0,0) then v else 0
  deriv_x q x y := by
    have hh := ((F.deriv_x q x y).const_mul c).add_const (if q=(0,0) then v else 0)
    simpa only [show (q.1+1,q.2)≠(0,0) by intro h; have := congrArg Prod.fst h; simp at this,
      if_false,add_zero] using hh
  deriv_y q x y := by
    have hh := ((F.deriv_y q x y).const_mul c).add_const (if q=(0,0) then v else 0)
    simpa only [show (q.1,q.2+1)≠(0,0) by intro h; have := congrArg Prod.snd h; simp at this,
      if_false,add_zero] using hh

theorem affine_norm_le (F : BivariateSmoothJet) (c v : ℂ) (q : ℕ×ℕ) (x y : ℝ) :
    ‖(F.affine c v).value q x y‖≤‖c‖*‖F.value q x y‖+‖v‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply add_le_add_left
  split_ifs <;> simp
end BivariateSmoothJet

namespace JetMonomial
variable {ι : Type*}

def cost (C : ι → (ℕ×ℕ) → ℝ) (l : JetMonomial ι) : ℝ :=
  (l.map (fun a=>C a.label a.order)).prod

theorem cost_nonneg (C : ι → (ℕ×ℕ) → ℝ) (hC : ∀ i q,0≤C i q) (l : JetMonomial ι) : 0≤cost C l := by
  induction l with
  | nil => exact zero_le_one
  | cons a l ih => exact mul_nonneg (hC a.label a.order) ih

theorem norm_eval_le_cost (J : ι → BivariateSmoothJet) (C : ι → (ℕ×ℕ) → ℝ)
    (x y : ℝ) (hJ : ∀ i q,‖(J i).value q x y‖≤C i q) (l : JetMonomial ι) :
    ‖eval J x y l‖≤cost C l := by
  induction l with
  | nil => simp [eval,cost]
  | cons a l ih =>
    have ha : ‖a.eval J x y‖≤C a.label a.order := by
      cases hb : a.conjugated <;> simpa only [JetFactor.eval,hb,Bool.false_eq_true,if_false,if_true,norm_star] using hJ a.label a.order
    apply (norm_mul_le _ _).trans
    exact mul_le_mul ha ih (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem cost_weight (w : ι → ℝ) (C : ι → (ℕ×ℕ) → ℝ) (l : JetMonomial ι) :
    cost (fun i q=>w i*C i q) l=((l.map JetFactor.label).map w).prod*cost C l := by
  simp only [cost,List.prod_map_mul,List.map_map,Function.comp_def]
end JetMonomial

namespace JetPolynomial
variable {ι : Type*}

def cost (C : ι → (ℕ×ℕ) → ℝ) (P : JetPolynomial ι) : ℝ :=
  (P.map (fun t=>‖t.1‖*JetMonomial.cost C t.2)).sum

theorem cost_nonneg (C : ι → (ℕ×ℕ) → ℝ) (hC : ∀ i q,0≤C i q) (P : JetPolynomial ι) : 0≤cost C P := by
  induction P with
  | nil => exact le_rfl
  | cons t P ih => exact add_nonneg (mul_nonneg (norm_nonneg _) (JetMonomial.cost_nonneg C hC _)) ih

theorem norm_eval_le_cost (J : ι → BivariateSmoothJet) (C : ι → (ℕ×ℕ) → ℝ)
    (x y : ℝ) (hJ : ∀ i q,‖(J i).value q x y‖≤C i q) (P : JetPolynomial ι) :
    ‖eval J x y P‖≤cost C P := by
  induction P with
  | nil => simp [eval,cost]
  | cons t P ih =>
    apply (norm_add_le _ _).trans
    apply add_le_add _ ih
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (JetMonomial.norm_eval_le_cost J C x y hJ t.2) (norm_nonneg _)

theorem cost_weight (w : ι → ℝ) (C : ι → (ℕ×ℕ) → ℝ) (P : JetPolynomial ι) (l : List ι)
    (hlabels : ∀ t∈P,t.2.map JetFactor.label=l) :
    cost (fun i q=>w i*C i q) P=(l.map w).prod*cost C P := by
  induction P with
  | nil => simp [cost]
  | cons t P ih =>
    rw [cost,List.map_cons,List.sum_cons,JetMonomial.cost_weight,hlabels t (by simp)]
    change _+(cost (fun i q=>w i*C i q) P)=_
    rw [ih (fun t ht=>hlabels t (by simp [ht]))]
    simp only [cost,List.map_cons,List.sum_cons]
    ring

/-- A polynomial representing a product of the specified zeroth jet factors. -/
def plainProduct (l : List ι) : JetPolynomial ι := [(1,l.map (fun i=>⟨i,(0,0),false⟩))]

@[simp] theorem eval_plainProduct (J : ι → BivariateSmoothJet) (x y : ℝ) (l : List ι) :
    eval J x y (plainProduct l)=(l.map (fun i=>(J i).value (0,0) x y)).prod := by
  simp [plainProduct,eval,JetMonomial.eval,JetFactor.eval,Function.comp_def]

theorem mixed_plainProduct_labels (l : List ι) (q : ℕ×ℕ) (t : ℂ×JetMonomial ι)
    (ht : t∈mixed (plainProduct l) q) : t.2.map JetFactor.label=l := by
  obtain ⟨s,hs,hc,hl,ho⟩ := mem_mixed q ht
  simp only [plainProduct,List.mem_singleton] at hs
  subst s
  simpa [List.map_map,Function.comp_def] using hl

/-- Differentiating a product preserves the product of its label weights.
In particular, one N^-1 coefficient remains N^-1 at every mixed order. -/
theorem jet_product_weight_bound (J : ι → BivariateSmoothJet) (F : BivariateSmoothJet)
    (l : List ι) (hzero : ∀ x y,F.value (0,0) x y=(l.map (fun i=>(J i).value (0,0) x y)).prod)
    (w : ι → ℝ) (C : ι → (ℕ×ℕ) → ℝ) (q : ℕ×ℕ) (x y : ℝ)
    (hJ : ∀ i r,‖(J i).value r x y‖≤w i*C i r) :
    ‖F.value q x y‖≤(l.map w).prod*cost C (mixed (plainProduct l) q) := by
  rw [jet_eq_mixed J (plainProduct l) F (by simpa only [eval_plainProduct] using hzero)]
  exact (norm_eval_le_cost J (fun i r=>w i*C i r) x y hJ _).trans_eq
    (cost_weight w C _ l (mixed_plainProduct_labels l q))

end JetPolynomial
end PolynomialWigner
