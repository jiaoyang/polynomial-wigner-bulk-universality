import PolynomialWigner_Paper.MicroDomain

noncomputable section
open Matrix MeasureTheory Filter
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {P : Pencil k d} {E r ξ C M : ℝ} {z : ℂ}
set_option maxHeartbeats 1100000

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def fullMax (G : Full d N) := ‖G‖

theorem fullMaxNonneg (G : Full d N) : 0 ≤ fullMax G := norm_nonneg _

theorem fullMaxEntry (G : Full d N) (a b : Fin (d+1)) (i j : Fin N) :
    ‖physicalBlocks G i j a b‖ ≤ fullMax G :=
  (norm_le_pi_norm (G (a,i)) (b,j)).trans (norm_le_pi_norm G (a,i))

theorem fullMaxOfPoint {G : Full d N} {t : ℝ} (g : Point G t C) : fullMax G ≤ C := by
  have hc := zero_le_one.trans g.const
  refine (Matrix.norm_le_iff hc).mpr ?_
  rintro ⟨a,i⟩ ⟨b,j⟩
  exact (entry_op (physicalBlocks G i j) a b).trans (g.block i j)

theorem heightDescent (F : P.PolynomialSchurFamily)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) (a : Near E M ξ N z)
    (g : Point (P.evaluate (upper z.re (floorHeight N ξ)) X)⁻¹ (floorHeight N ξ) C) :
    fullMax (P.evaluate z X)⁻¹ ≤ M*C*(N:ℝ)^ξ := by
  have hd := F.height_norm_bound X hX z.re (abs_pos.mpr a.off) a.height
  rw [fullMax,P.inverse_norm_upper_reflection X hX z]
  apply hd.trans
  apply (mul_le_mul_of_nonneg_left (fullMaxOfPoint g)
    (div_nonneg g.pos.le (abs_nonneg _))).trans
  have hh : floorHeight N ξ/|z.im| ≤ M*(N:ℝ)^ξ := by
    rw [← floorScale hn]
    apply le_trans _ (le_of_eq (show floorHeight N ξ*(M*N) = _ by ring))
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left a.depth g.pos.le
  exact (mul_le_mul_of_nonneg_right hh (zero_le_one.trans g.const)).trans_eq (by ring)
end

open scoped Matrix.L2OpNorm

def descentCost (d : ℕ) (M C : ℝ) := blockConstant d * (M*C)

theorem microBlocks (F : P.PolynomialSchurFamily)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) (a : Near E M ξ N z)
    (g : Point (P.evaluate (upper z.re (floorHeight N ξ)) X)⁻¹ (floorHeight N ξ) C) :
    (∀ i j, ‖P.physicalResolvent z X i j‖ ≤ descentCost d M C*(N:ℝ)^ξ) ∧
    ‖P.resolventMean z X‖ ≤ descentCost d M C*(N:ℝ)^ξ := by
  let G := (P.evaluate z X)⁻¹
  have ht := heightDescent F X hX hn a g
  have hl := blockConstant_nonneg (d:=d)
  have hp : 0 ≤ fullMax G := fullMaxNonneg G
  have h (i j) : ‖physicalBlocks G i j‖ ≤ descentCost d M C*(N:ℝ)^ξ := by
    have hm := maxEntry_le_of_bound (physicalBlocks G i j) _ hp
      (fun a b => fullMaxEntry G a b i j)
    exact (opNorm_le _).trans ((mul_le_mul_of_nonneg_left (hm.trans ht) hl).trans_eq
      (mul_assoc _ _ _).symm)
  exact ⟨h,meanBound G ((norm_nonneg _).trans (h ⟨0,hn⟩ ⟨0,hn⟩)) h⟩

#print axioms microBlocks
end PolynomialWigner.Paper45
