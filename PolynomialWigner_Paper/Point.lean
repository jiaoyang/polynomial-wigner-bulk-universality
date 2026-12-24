import PolynomialWigner_Paper.Schur
import PolynomialWigner_Paper.Dual
import PolynomialWigner.SchurBootstrapWard

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d N k : ℕ}
set_option maxHeartbeats 1100000

abbrev Full (d N : ℕ) := Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ

structure Point (G : Full d N) (η C : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1
  const : 1 ≤ C
  block : ∀ i j, ‖physicalBlocks G i j‖ ≤ C
  operator : ‖G‖ ≤ C / η
  row : ∀ i, rowEnergy G i ≤ C / η
  col : ∀ j, rowEnergy Gᴴ j ≤ C / η

theorem Point.adjoint {G : Full d N} {η C : ℝ} (h : Point G η C) : Point Gᴴ η C := by
  refine ⟨h.pos,h.small,h.const,?_,?_,h.col,?_⟩
  · intro i j
    change ‖(physicalBlocks G j i)ᴴ‖ ≤ C
    rw [Matrix.l2_opNorm_conjTranspose]
    exact h.block j i
  · rw [Matrix.l2_opNorm_conjTranspose]; exact h.operator
  · rw [conjTranspose_conjTranspose]; exact h.row

theorem wardColumn {m : Type*} [Fintype m] [DecidableEq m] (G R : Matrix m m ℂ)
    {η C M : ℝ} (hc : 0 < C) (he : 0 < |η|) (hs : |η| ≤ 1)
    (hw : WardOrder G (hermitianImag R) η C) (hr : ∀ i, ‖R i i‖ ≤ M) (i : m) :
    rowEnergy Gᴴ i ≤ (C+C*M)/|η| := by
  have h := (hw (Pi.single i 1)).2
  have heq : energy (Pi.single i (1:ℂ)) = 1 := by
    unfold energy
    rw [Finset.sum_eq_single i] <;> simp_all [Pi.single_apply]
  have hstar : star (Pi.single i 1 : m → ℂ) = Pi.single i (1:ℂ) := by
    ext j
    simp [Pi.single_apply]
  rw [heq,mul_one,hstar,single_dotProduct,one_mul,mulVec_single_one (hermitianImag R),Matrix.transpose_apply,
    schur_hermitianImag_diagonal_re] at h
  have he' : rowEnergy Gᴴ i = energy (G *ᵥ Pi.single i 1) := by
    simp [rowEnergy,energy,mulVec_single_one]
  rw [he']
  apply h.trans
  rw [add_div,div_mul_eq_mul_div]
  apply add_le_add (le_div_self hc.le he hs)
  exact (le_abs_self _).trans (by
    rw [abs_div,abs_mul,abs_of_pos hc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hr i)) hc.le) he.le)

theorem pointOfSchur {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hx : ∀ r, (X r)ᴴ = X r)
    (z : ℂ) {C M : ℝ} (hc : 0 < C) (hm : 0 < M) (hz : z.im ≠ 0) (hs : |z.im| ≤ 1)
    (h : SchurIdentities S X z C) (hb : ∀ i j, ‖P.physicalResolvent z X i j‖ ≤ M) :
    Point (P.evaluate z X)⁻¹ |z.im| (1+M+2*(C+C^2)+(C+C*M)) := by
  let G := (P.evaluate z X)⁻¹
  obtain ⟨hg,_,_,_,_,_,_,_,_,_,hdv,h1,h2⟩ := h
  have hd := (le_add_of_nonneg_right (norm_nonneg _)).trans hdv
  have hv := (le_add_of_nonneg_left (norm_nonneg _)).trans hdv
  have hd' : L2ActionBound (S.schurBackground X) C :=
    (l2ActionBound_opNorm _).mono (norm_nonneg _) hd
  have hv' : L2ActionBound (S.schurLift X) C :=
    (l2ActionBound_opNorm _).mono (norm_nonneg _) hv
  have he := abs_pos.mpr hz
  have hr : ∀ i, ‖G i i‖ ≤ M := by
    rintro ⟨a,i⟩
    exact (entry_op (P.physicalResolvent z X i i) a a).trans (hb i i)
  have hm' := mul_pos hc hm
  refine ⟨he,hs,by nlinarith,fun i j => (hb i j).trans (by nlinarith),?_,?_,?_⟩
  · have ht := l2ActionBound_schur_resolvent _ _ _ (hp N X hx) z.re z.im he hs
      C C hc.le hc.le hd' hv' (hv'.conjTranspose hc.le)
    unfold schurHermitianResolvent at ht
    rw [Complex.re_add_im,← hg] at ht
    exact (l2OpNorm_le_of_action _ _ (by positivity) ht).trans
      (div_le_div_of_nonneg_right (by nlinarith) he.le)
  · intro i
    have hi := wardColumn Gᴴ G hc he hs h2 hr i
    rw [conjTranspose_conjTranspose] at hi
    exact hi.trans (div_le_div_of_nonneg_right (by nlinarith) he.le)
  · intro j
    exact (wardColumn G G hc he hs h1 hr j).trans (div_le_div_of_nonneg_right (by nlinarith) he.le)

end PolynomialWigner.Paper45
