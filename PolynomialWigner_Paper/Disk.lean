import PolynomialWigner_Paper.Replacement

noncomputable section
open Matrix Filter
open scoped Matrix.L2OpNorm Topology
namespace PolynomialWigner.Paper45
variable {k d : ℕ}
set_option maxHeartbeats 1200000

def coeffSum (P : Pencil k d) := ∑ r, ‖P.K r‖

theorem coeffSum_nonneg (P : Pencil k d) : 0 ≤ coeffSum P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coeffSum_entry (P : Pencil k d) (r : Fin k) (i j : Fin (d+1)) :
    ‖P.K r i j‖ ≤ coeffSum P :=
  (entry_op _ i j).trans (Finset.single_le_sum (f:=fun l => ‖P.K l‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ r))

def entryRadius (ε : ℝ) (N : ℕ) := (N:ℝ)^(-(1:ℝ)/2 + ε)

theorem radius_small {ε : ℝ} (he : ε < 1/4) :
    Tendsto (entryRadius ε) atTop (𝓝 0) := by
  have h : 0 < 1/2 - ε := by linarith
  simpa only [entryRadius,show -(1/2-ε) = -(1:ℝ)/2+ε by ring] using
    (tendsto_rpow_neg_atTop h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- The small disk can be fixed before choosing the size, data, entry, or spectral point. -/
theorem replacementDisk {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    {R C : ℝ} (hc : 1 ≤ C) :
    ∃ ρ D L : ℝ, 0 < ρ ∧ 0 ≤ D ∧ 1 ≤ L ∧
      ∀ (N : ℕ) [NeZero N] (a : EntryIndex k N) (y : OtherEntry a → ℂ)
        (z x w : ℂ) (t : ℝ), 0 ≤ t → t ≤ ρ → z.im ≠ 0 → |z.im| ≤ 1 →
        ‖x‖ ≤ t → ‖w‖ ≤ 2*t → (∀ s, ‖frozen a y x s‖ ≤ R) →
        (∀ i j, ‖P.physicalResolvent z (frozen a y x) i j‖ ≤ C) →
        (∀ i j, ‖P.physicalResolvent z (frozen a y w) i j -
          P.physicalResolvent z (frozen a y x) i j‖ ≤ D*t) ∧
        (∀ s, ‖frozen a y w s‖ ≤ R+6) ∧
        PriorBounds (P.evaluate z (frozen a y w))⁻¹ |z.im| L ∧
        PriorBounds ((P.evaluate z (frozen a y w))⁻¹)ᴴ |z.im| L := by
  let d := Fintype.card κ
  let K := coeffSum P
  let D := changeCost d C K
  let M := C + D
  have hk : 0 ≤ K := coeffSum_nonneg _
  have hcc := zero_lt_one.trans_le hc
  have hd : 0 ≤ D := by
    have hb := blockConstant_nonneg (d:=d)
    have hs : 0 ≤ supportSize d := Nat.cast_nonneg _
    unfold D changeCost
    positivity
  have hm : 0 < M := add_pos_of_pos_of_nonneg hcc hd
  obtain ⟨ρ,hρ,hs⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ)<1/2)
    (supportSize d^2*C*(4*K*3))
  obtain ⟨J,hJ,hj⟩ := schurIdentities S hp (R+6)
  refine ⟨min ρ 1,D,1+M+2*(J+J^2)+(J+J*M),lt_min hρ zero_lt_one,hd,by
    nlinarith [mul_pos hJ hm],?_⟩
  intro N _ a y z x w t ht ht' hz he hx hw hu hg
  have h1 : t ≤ 1 := (le_min_iff.mp ht').2
  have h2 : supportSize d^2*C*(4*K*(3*t)) ≤ 1/2 := by
    rw [← mul_assoc,← mul_assoc]
    apply le_trans _ hs.le
    have ha : 0 ≤ supportSize d := Nat.cast_nonneg _
    have hb := (le_min_iff.mp ht').1
    calc
      _ = supportSize d^2*C*(4*K*3)*t := by ring
      _ ≤ _ := by gcongr
  have hdif := replacementDifference P (S.realizes hp) a y z x w hz hcc.le hk ht (coeffSum_entry P)
    hg h2 hx hw
  have hu' : ∀ s, ‖frozen a y w s‖ ≤ R+6 := by
    intro s
    apply (frozenNorm a y x w s).trans
    exact add_le_add (hu s) (by linarith [norm_sub_le w x])
  have hg' : ∀ i j, ‖P.physicalResolvent z (frozen a y w) i j‖ ≤ M := by
    intro i j
    have h0 := (hdif i j).trans (mul_le_of_le_one_right hd h1)
    have hh := norm_add_le (P.physicalResolvent z (frozen a y w) i j -
      P.physicalResolvent z (frozen a y x) i j) (P.physicalResolvent z (frozen a y x) i j)
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add h0 (hg i j)).trans_eq (add_comm _ _))
  have hh := hermitianMatricesFromEntries_hermitian (replaceEntry a w y)
  have hp' := pointOfSchur S hp _ hh z hJ hm hz he (hj N _ hh hu' z hz) hg'
  exact ⟨hdif,hu',hp'.prior,hp'.adjoint.prior⟩

#print axioms replacementDisk
end PolynomialWigner.Paper45
