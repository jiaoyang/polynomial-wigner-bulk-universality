import PolynomialWigner_Paper.WardPair

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

theorem contractionEnergy {G B : Full d N} (h : ‖B‖ ≤ 1) :
    entryEnergy (B*G) ≤ entryEnergy G := by
  simpa using entryEnergy_mul_le B G ((l2ActionBound_opNorm _).mono (norm_nonneg _) h)

theorem jointWard {G H A : Full d N} {η L Z : ℝ}
    (g : Point G η C) (f : Point H η C) (hA : ‖A‖ ≤ 1)
    (hw : WardOrder G (hermitianImag G) z.im L)
    (hv : WardOrder Hᴴ (hermitianImag H) w.im L) (hl : 0 < L)
    (he : η ≤ |z.im|) (hf : η ≤ |w.im|)
    (ha : hermitianImag G = (z.im:ℂ) • (Gᴴ*fullPhysicalLift (distinguished d)*G))
    (ht : ‖trace (hermitianImag G*A*hermitianImag H*Aᴴ)‖ ≤ Z) :
    entryEnergy (G*A*H) ≤ L*(dimC d*C*N/η) +
      L*(L*(dimC d*C*N/η) + L/η^2*Z) := by
  let J : Full d N := fullPhysicalLift (distinguished d)
  have hj : ‖J‖ ≤ 1 := (liftNorm _).trans (distinguishedBound _)
  have he' := g.pos
  have hz := abs_pos.mp (he'.trans_le he)
  have hz' := (norm_nonneg _).trans ht
  have h1 := wardFirst hw hz ha JGram (A*H)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (fullPhysicalLift _ * G)] at h1
  have h2 := wardSecond hv hl.le ha JGram hz A
  have h3 : entryEnergy (J*G*A) ≤ dimC d*C*N/η := by
    rw [← entryEnergy_conjTranspose,conjTranspose_mul]
    exact (contractionEnergy (by rw [Matrix.l2_opNorm_conjTranspose]; exact hA)).trans (by
      rw [entryEnergy_conjTranspose]
      exact (contractionEnergy hj).trans g.total)
  apply h1.trans
  refine add_le_add (mul_le_mul_of_nonneg_left ((contractionEnergy hA).trans f.total) hl.le)
    (mul_le_mul_of_nonneg_left (h2.trans (add_le_add (mul_le_mul_of_nonneg_left h3 hl.le)
      (mul_le_mul ?_ ht (norm_nonneg _) (by positivity)))) hl.le)
  rw [sq]
  exact div_le_div_of_nonneg_left hl.le (by positivity) (mul_le_mul he hf he'.le (abs_nonneg _))

def hsCost (d : ℕ) (C L K : ℝ) :=
  L*(dimC d*C) + L*(L*(dimC d*C) + L*dimC d*(K+1))

theorem hsScale {η L x : ℝ} (hc : 1 ≤ C) (hl : 0 < L) (hk : 0 < K) (hx : 1 ≤ x)
    (he : 0 < η) (hu : η ≤ 1) :
    L*(dimC d*C*N/η) +
      L*(L*(dimC d*C*N/η) + L/η^2*((N:ℝ)*(dimC d*(K+x*psi N η)))) ≤
    hsCost d C L K * x * (N:ℝ) / η^2 * (1+psi N η) := by
  have hd := dimC_pos (d:=d)
  have hc' := zero_le_one.trans hc
  have hx' := zero_le_one.trans hx
  have hp : 0 ≤ psi N η := by unfold psi; positivity
  have ha : η ≤ x*(1+psi N η) := hu.trans (one_le_mul_of_one_le_of_one_le hx (by linarith))
  have hb : K+x*psi N η ≤ (K+1)*(x*(1+psi N η)) := by
    nlinarith [mul_nonneg hk.le (mul_nonneg hx' hp),mul_le_mul_of_nonneg_left hx hk.le]
  have hh : dimC d*C*N/η ≤ dimC d*C*N/η^2*(x*(1+psi N η)) := by
    calc
      _ = dimC d*C*N/η^2*η := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hh hl.le)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hh hl.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb hd.le) (Nat.cast_nonneg N)) (by positivity))) hl.le))
  unfold hsCost
  exact le_of_eq (by ring)

#print axioms jointWard
end PolynomialWigner.Paper45
