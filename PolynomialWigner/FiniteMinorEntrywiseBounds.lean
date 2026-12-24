import PolynomialWigner.SchurDiagonalInverse

/-! Deterministic propagation of entrywise closeness through finitely many
actual Schur deletions. The only structural inputs are inverse and deletion
identities, not probabilistic or size estimates. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem finite_deletion_entrywise_bound
    (G QG : Finset ι → ι → ι → InternalMatrix d) (M Q : InternalMatrix d)
    (hMQ : M*Q=1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀i j,‖G ∅ i j-(if i=j then M else 0)‖ ≤ δ)
    (hleft : ∀S a,a∉S→QG S a a*G S a a=1)
    (hremove : ∀S a i j,a∉S→i∉insert a S→j∉insert a S→
      G (insert a S) i j=G S i j-G S i a*QG S a a*G S a j)
    (S : Finset ι)
    (hsmall : (d+1:ℝ)^2*((2:ℝ)^S.card*δ)*‖Q‖ ≤ 1/2) :
    ∀i j,i∉S→j∉S→‖G S i j-(if i=j then M else 0)‖ ≤ (2:ℝ)^S.card*δ := by
  induction S using Finset.induction_on with
  | empty => simpa using fun i j (_ : i∉(∅:Finset ι)) (_ : j∉(∅:Finset ι))=>hbase i j
  | @insert a S ha ih =>
    have hpow : (2:ℝ)^S.card ≤ (2:ℝ)^(insert a S).card := by
      rw [Finset.card_insert_of_not_mem ha,pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) S.card]
    have hsmallS : (d+1:ℝ)^2*((2:ℝ)^S.card*δ)*‖Q‖ ≤ 1/2 := by
      apply le_trans _ hsmall
      gcongr
    have hi := ih hsmallS
    have hqa : ‖QG S a a‖ ≤ 2*‖Q‖ := by
      apply internalMatrix_leftInverse_norm_of_close _ _ M Q (hleft S a ha) hMQ
      apply le_trans _ hsmallS
      gcongr
      simpa using hi a a ha ha
    intro i j hiS hjS
    have hiS' : i∉S := fun hh=>hiS (Finset.mem_insert_of_mem hh)
    have hjS' : j∉S := fun hh=>hjS (Finset.mem_insert_of_mem hh)
    have hia : i≠a := by intro he; subst i; exact hiS (Finset.mem_insert_self _ _)
    have haj : a≠j := by intro he; subst j; exact hjS (Finset.mem_insert_self _ _)
    have hia' : ‖G S i a‖ ≤ (2:ℝ)^S.card*δ := by simpa only [hia,ite_false,sub_zero] using hi i a hiS' ha
    have haj' : ‖G S a j‖ ≤ (2:ℝ)^S.card*δ := by simpa only [haj,ite_false,sub_zero] using hi a j ha hjS'
    have hcorr : ‖G S i a*QG S a a*G S a j‖ ≤ (2:ℝ)^S.card*δ := by
      have hh : ‖G S i a*QG S a a*G S a j‖ ≤
          2*(d+1:ℝ)^2*‖Q‖*((2:ℝ)^S.card*δ)^2 := by
        apply (internalMatrix_norm_mul_le _ _).trans
        apply le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
        calc
          _ ≤ (d+1:ℝ)*((d+1:ℝ)*((2:ℝ)^S.card*δ)*(2*‖Q‖))*((2:ℝ)^S.card*δ) := by gcongr
          _ = _ := by ring
      apply hh.trans
      have hs := mul_le_mul_of_nonneg_right hsmallS (show 0 ≤ 2*((2:ℝ)^S.card*δ) by positivity)
      nlinarith
    rw [hremove S a i j ha hiS hjS]
    have hid : G S i j-G S i a*QG S a a*G S a j-(if i=j then M else 0)=
        (G S i j-(if i=j then M else 0))-G S i a*QG S a a*G S a j := by abel
    rw [hid]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hi i j hiS' hjS') hcorr).trans_eq
    rw [Finset.card_insert_of_not_mem ha,pow_succ]
    ring

end PolynomialWigner
