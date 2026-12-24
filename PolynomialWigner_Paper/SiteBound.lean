import PolynomialWigner_Paper.OddCuts
import PolynomialWigner_Paper.Orientation

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {N k : ℕ} {η b c : ℝ} {n m p t : ℕ}
set_option maxHeartbeats 1050000

abbrev Upper (N : ℕ) := {ij : Fin N × Fin N // ij.1 ≤ ij.2}

theorem upperLe (f : Fin N → Fin N → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ a : Upper N, f a.1.1 a.1.2) ≤ total f := by
  let u := fun a : Fin N × Fin N => f a.1 a.2
  have hi := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=u) (Finset.subset_univ ((Finset.univ : Finset (Upper N)).image Subtype.val))
    (fun a _ _ => hf _ _)
  rw [Finset.sum_image (Subtype.val_injective.injOn),Fintype.sum_prod_type] at hi
  exact hi

/-- At total derivative order at most two, odd insertion parity gives
the chain summation gain. The two parameters count derivatives and
undifferentiated marked insertions separately. -/
structure SiteBound (η : ℝ) (n p : ℕ) (b : ℝ) (f : Upper N → ℂ) : Prop where
  pos : 0 ≤ b
  each : ∀ a, ‖f a‖ ≤ b
  gain : n ≤ 2 → (n+p)%2 = 1 → ∑ a, ‖f a‖ ≤ siteGain N η*b

variable {f g : Upper N → ℂ}

theorem SiteBound.all (h : SiteBound η n p b f) : ∑ a, ‖f a‖ ≤ (N:ℝ)^2*b := by
  apply (Finset.sum_le_sum (fun a _ => h.each a)).trans
  apply (upperLe (fun _ _ => b) (fun _ _ => h.pos)).trans_eq
  simp [total]; ring

theorem SiteBound.mono (h : SiteBound η n p b f) (hbc : b ≤ c) : SiteBound η n p c f :=
  ⟨h.pos.trans hbc,fun a => (h.each a).trans hbc,
    fun hn hp => (h.gain hn hp).trans (mul_le_mul_of_nonneg_left hbc (by unfold siteGain; positivity))⟩

theorem SiteBound.add (h : SiteBound η n p b f) (i : SiteBound η n p c g) :
    SiteBound η n p (b+c) (fun a => f a + g a) := by
  refine ⟨add_nonneg h.pos i.pos, fun a => (norm_add_le _ _).trans (add_le_add (h.each a) (i.each a)),?_⟩
  intro hn hp
  apply (Finset.sum_le_sum fun a _ => norm_add_le (f a) (g a)).trans
  rw [Finset.sum_add_distrib,mul_add]
  exact add_le_add (h.gain hn hp) (i.gain hn hp)

theorem SiteBound.phase (h : SiteBound η n p b f) {u : Upper N → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) :
    SiteBound η n p b (fun a => u a * f a) := by
  have hh (a) : ‖u a * f a‖ ≤ ‖f a‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hu a)
  exact ⟨h.pos,fun a => (hh a).trans (h.each a),
    fun hn hp => (Finset.sum_le_sum fun a _ => hh a).trans (h.gain hn hp)⟩

theorem SiteBound.star (h : SiteBound η n p b f) :
    SiteBound η n p b (fun a => star (f a)) := by
  refine ⟨h.pos,fun a => by simpa using h.each a,?_⟩
  simpa using h.gain

theorem SiteBound.mul (h : SiteBound η n p b f) (i : SiteBound η m t c g) :
    SiteBound η (n+m) (p+t) (b*c) (fun a => f a * g a) := by
  refine ⟨mul_nonneg h.pos i.pos,fun a => by
    rw [norm_mul]; exact mul_le_mul (h.each _) (i.each _) (norm_nonneg _) h.pos,?_⟩
  intro hn hp
  simp only [norm_mul]
  by_cases ht : (n+p)%2=1
  · apply (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (i.each a) (norm_nonneg (f a))).trans
    rw [← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.gain (by omega) ht) i.pos
  apply (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.each a) (norm_nonneg (g a))).trans
  rw [← Finset.mul_sum,mul_left_comm (siteGain _ _)]
  exact mul_le_mul_of_nonneg_left (i.gain (by omega) (by omega)) h.pos

theorem siteList {α : Type*} (u : List α) (φ : α → Upper N → ℂ)
    (h : ∀ x ∈ u, SiteBound η n p b (φ x)) :
    SiteBound η n p (u.length*b) (fun a => (u.map fun x => φ x a).sum) := by
  induction u with
  | nil => constructor <;> simp
  | cons x u ih =>
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,List.sum_cons,
      add_comm ((u.length:ℝ)*b)]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem siteBlend (a : Fin k) (l : List Bool) (φ : List Bool → Upper N → ℂ)
    (h : ∀ u : List Bool, u.length=l.length → SiteBound η n p b (φ u)) :
    SiteBound η n p (2^l.length*b) (fun j => blend (coeff (a,j)) l (fun u => φ u j)) := by
  induction l generalizing b φ with
  | nil => simpa [blend] using h [] rfl
  | cons s l ih =>
    rw [List.length_cons,pow_succ,mul_assoc,two_mul]
    apply ih (b:=b+b) (fun u j => coeff (a,j) s false * φ (false::u) j +
      coeff (a,j) s true * φ (true::u) j)
    intro u hu
    exact ((h _ (by simp [hu])).phase (fun _ => coeffNorm _ _ _)).add
      ((h _ (by simp [hu])).phase (fun _ => coeffNorm _ _ _))

#print axioms siteBlend
end PolynomialWigner.Paper45
