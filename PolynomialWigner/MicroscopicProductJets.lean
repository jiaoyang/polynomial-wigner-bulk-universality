import PolynomialWigner.ActualSingleProductJets
import PolynomialWigner.JetProductBounds

/-! The genuine product jets in Lemma 4.3 retain one normalized entry-trace
factor at every mixed order. The remaining constant is an explicit finite
product-rule polynomial in the original one-resolvent bound. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000

namespace SingleResolventTraceData
variable {k d N : ℕ} (S : SingleResolventTraceData d) (P : Pencil k d)

theorem jet_eq_affine (p : NCPolynomial k) (hP : P.Realizes p)
    (a : EntryIndex k N) (y : OtherEntry a → ℂ) (q : ℕ×ℕ) (x t : ℝ) :
    (S.jet P p hP a y).value q x t=
      ((P.hermitianSingleResolventJet p hP S.z S.hz a y
        (projectedPhysicalTrace (N:ℂ)⁻¹ S.B)).affine S.scale S.shift).value q x t := by
  apply BivariateSmoothJet.value_eq_of_zero_eq
  intro x t
  simp only [jet,expression,SmoothTestExpression.smoothJet_value_zero,
    SmoothTestExpression.eval,BivariateSmoothJet.affine,if_pos rfl,ite_true]

theorem microscopic_jet_bound (p : NCPolynomial k) (hP : P.Realizes p)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (M K : ℝ) (hM : 0≤M) (hK : 0≤K) (hN : 0<N)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K) (q : ℕ×ℕ) (x y : ℝ)
    (hG : ∀ i j,‖((P.evaluate S.z
      (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩:ℂ) y₀)))⁻¹) i j‖≤M) :
    ‖(S.jet P p hP a y₀).value q x y‖≤
      (‖S.scale‖*(∑ i,∑ j,‖S.B i j‖))*
        SupportedResolventWord.boundConstant M (((2*(d+1):ℕ):ℝ)^2*(2*K))
          (SupportedResolventWord.mixedSingle q)+‖S.shift‖ := by
  rw [S.jet_eq_affine]
  apply (BivariateSmoothJet.affine_norm_le _ _ _ _ _ _).trans
  have hb := P.microscopic_projected_trace_jet_bound p hP S.z S.hz a y₀ S.B M K hM hK hN hKentries q x y hG
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) _).trans_eq (by ring)
end SingleResolventTraceData

/-- The exact derivative budget; label `none` denotes the entry trace. -/
def singleProductAtomBudget {ι : Type*} (d : ℕ) (M K B : ℝ) : Option ι → (ℕ×ℕ) → ℝ
  | none,q => (((2*(d+1):ℕ):ℝ)^2*(2*K))*
      SupportedResolventWord.boundConstant M (((2*(d+1):ℕ):ℝ)^2*(2*K)) (SupportedResolventWord.mixedSingle q)
  | some _,q => B*SupportedResolventWord.boundConstant M (((2*(d+1):ℕ):ℝ)^2*(2*K))
      (SupportedResolventWord.mixedSingle q)+B

def singleProductDerivativeBudget {ι : Type*} (d : ℕ) (l : List ι) (q : ℕ×ℕ) (M K B : ℝ) : ℝ :=
  JetPolynomial.cost (singleProductAtomBudget d M K B)
    (JetPolynomial.mixed (JetPolynomial.plainProduct (none::l.map some)) q)

theorem singleProductAtomBudget_nonneg {ι : Type*} (d : ℕ) (M K B : ℝ)
    (hM : 0≤M) (hK : 0≤K) (hB : 0≤B) (i : Option ι) (q : ℕ×ℕ) :
    0≤singleProductAtomBudget d M K B i q := by
  have hw := SupportedResolventWord.boundConstant_nonneg _ _ hM
    (show 0≤(((2*(d+1):ℕ):ℝ)^2*(2*K)) by positivity) (SupportedResolventWord.mixedSingle q)
  cases i <;> dsimp [singleProductAtomBudget] <;> positivity

theorem singleProductDerivativeBudget_nonneg {ι : Type*} (d : ℕ) (l : List ι) (q : ℕ×ℕ)
    (M K B : ℝ) (hM : 0≤M) (hK : 0≤K) (hB : 0≤B) :
    0≤singleProductDerivativeBudget d l q M K B :=
  JetPolynomial.cost_nonneg _ (singleProductAtomBudget_nonneg d M K B hM hK hB) _

/-- All mixed derivatives of τ_N(A_αG)∏s_j have the same N⁻¹ normalization.
Only original resolvent entries and the fixed deterministic matrices occur
in the hypotheses. -/
theorem microscopic_singleEntryProductJet_bound
    {k d N : ℕ} {ι : Type*} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (S : ι → SingleResolventTraceData d) (l : List ι)
    (v : EntryIndex k N × Bool) (y₀ : OtherEntry v.1 → ℂ)
    (M K B : ℝ) (hM : 0≤M) (hK : 0≤K) (hN : 0<N)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ i,‖(S i).scale‖*(∑ a,∑ b,‖(S i).B a b‖)≤B)
    (hshift : ∀ i,‖(S i).shift‖≤B) (q : ℕ×ℕ) (x y : ℝ)
    (hζG : ∀ i j,‖((P.evaluate ζ
      (hermitianMatricesFromEntries (replaceEntry v.1 (⟨x,y⟩:ℂ) y₀)))⁻¹) i j‖≤M)
    (hG : ∀ s i j,‖((P.evaluate (S s).z
      (hermitianMatricesFromEntries (replaceEntry v.1 (⟨x,y⟩:ℂ) y₀)))⁻¹) i j‖≤M) :
    ‖(singleEntryProductJet P p hP ζ hζ (l.map S) v y₀).value q x y‖≤
      (N:ℝ)⁻¹*singleProductDerivativeBudget d l q M K B := by
  let J : Option ι → BivariateSmoothJet
    | none => P.hermitianSingleResolventJet p hP ζ hζ v.1 y₀
        (normalizedFullTracePairing N (P.actualHermitianDirections v.1 v.2))
    | some i => (S i).jet P p hP v.1 y₀
  let w : Option ι → ℝ | none => (N:ℝ)⁻¹ | some _ => 1
  have hzero (s t : ℝ) :
      (singleEntryProductJet P p hP ζ hζ (l.map S) v y₀).value (0,0) s t=
        ((none::l.map some).map (fun i=>(J i).value (0,0) s t)).prod := by
    simp only [singleEntryProductJet,singleTraceProductJet,SmoothTestExpression.smoothJet_value_zero,
      SmoothTestExpression.eval,SmoothTestExpression.eval_product,List.map_cons,List.prod_cons,
      List.map_map,Function.comp_def,J]
  have hj (i : Option ι) (r : ℕ×ℕ) : ‖(J i).value r x y‖≤w i*singleProductAtomBudget d M K B i r := by
    cases i with
    | none =>
      have hb := P.microscopic_entry_trace_jet_bound p hP ζ hζ v.1 v.2 y₀ M K hM hK hKentries r x y hζG
      simpa only [J,w,singleProductAtomBudget,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hb
    | some i =>
      have hb := (S i).microscopic_jet_bound P p hP v.1 y₀ M K hM hK hN hKentries r x y (hG i)
      have hw := SupportedResolventWord.boundConstant_nonneg _ _ hM
        (show 0≤(((2*(d+1):ℕ):ℝ)^2*(2*K)) by positivity) (SupportedResolventWord.mixedSingle r)
      exact hb.trans (by simpa only [J,w,singleProductAtomBudget,one_mul] using
        (add_le_add (mul_le_mul_of_nonneg_right (hB i) hw) (hshift i)))
  have hh := JetPolynomial.jet_product_weight_bound J _ (none::l.map some) hzero w
    (singleProductAtomBudget d M K B) q x y hj
  simpa [w,List.map_map,Function.comp_def,singleProductDerivativeBudget] using hh

end PolynomialWigner
