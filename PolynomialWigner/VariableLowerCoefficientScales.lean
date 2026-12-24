import PolynomialWigner.LowerSourceArithmetic
import PolynomialWigner.VariableMomentCoefficientScales

/-! The actual lower-order coefficients at the mesoscopic scale. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace VariableActualMomentEvent
variable {k d n m R : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {W : WignerInput k β Ω μ} {P : Pencil k d} {T : ℕ → Fin n → TwoResolventTraceData d}
variable (H : VariableActualMomentEvent W P T m R)

set_option maxHeartbeats 800000 in
/-- The explicit source, second cumulant and higher cumulant coefficients
have the powers in (3.60). Every constant is chosen before N and the loss δ. -/
theorem exists_lower_coefficient_scales (P₀ Bmax Mmax B₀ B₁ Ch CE : ℝ)
    (hP₀ : 0 ≤ P₀) (hBmax : 0 ≤ Bmax) (hMmax : 0 ≤ Mmax)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hCh : 0 ≤ Ch) (hCE : 0 ≤ CE)
    (hφ : ∀ N i, ‖H.functionalMap N i‖ ≤ P₀)
    (hBa : ∀ N i, ‖(T N i).Ba‖ ≤ Bmax) (hMt : ∀ N i, ‖H.Mt N i‖ ≤ Mmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ δ : ℝ, 1 ≤ δ →
      1 ≤ (N : ℝ)*H.η N → H.ε N ≤ CE*(H.η N+δ/((N : ℝ)*H.η N)) →
      H.B N ≤ B₀+B₁*δ/((N : ℝ)*(H.η N)^2) →
      nonlinearCutConstant m n H.truncation (H.Ccut N) ≤ Ch*δ →
      H.CGs N≤δ → H.CY N≤δ → H.CT N≤δ →
      H.totalLower N ≤ C*δ^2*(1+1/((N : ℝ)^2*(H.η N)^3)) ∧
      H.totalHalf N ≤ C*δ^2/((N : ℝ)*H.η N*Real.sqrt (H.η N)) := by
  rcases H.nonneg with ⟨_hCr,hK,_hCB,_hP,_hM,hCG,hCY,hCT,hV,hA⟩
  let CK := ∑ r, ‖P.K r‖^2
  have hCK : 0 ≤ CK := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let cA := P₀*H.A*(2*CK+‖distinguished d‖)
  let cb := P₀*Bmax*(Mmax+2*CE)
  let cs := cb+cA*((1+CE)*(2*B₀+2*B₁))
  let cd := 8*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
    P₀*‖internalTraceFunctional d‖*H.K^2*(1+2*m*n)*1*1
  let ch := 2*P₀*(H.V+3)*CK*1*1
  have hcA : 0 ≤ cA := by dsimp [cA]; positivity
  have hcb : 0 ≤ cb := by dsimp [cb]; positivity
  have hcs : 0 ≤ cs := by dsimp [cs]; positivity
  have hκ₁ := W.entryCumulantBudget_nonneg (1,0)
  have hκ₂ := W.entryCumulantBudget_nonneg (0,1)
  have hcd : 0 ≤ cd := by dsimp [cd]; positivity
  have hch : 0 ≤ ch := by dsimp [ch]; positivity
  let C := 1+(n : ℝ)*(cs+cd+Ch+ch+Ch)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N hN δ hδ hNη herror houtput hcut hCGbound hCYbound hCTbound
  have hCGN := hCG N
  have hCYN := hCY N
  have hCTN := hCT N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hη := H.eta_pos N
  have hηone := H.eta_le_one N hN
  have hε := H.epsilon_nonneg N
  have hB := H.B_nonneg N
  have hδ₀ : 0 ≤ δ := zero_le_one.trans hδ
  have hδsq : δ ≤ δ^2 := by nlinarith only [hδ]
  have honesq : 1 ≤ δ^2 := hδ.trans hδsq
  have heps : H.ε N ≤ 2*CE*δ := by
    apply herror.trans
    have hd := div_le_self hδ₀ hNη
    have hh : H.η N+δ/((N : ℝ)*H.η N) ≤ 2*δ := by linarith only [hηone,hd,hδ]
    exact (mul_le_mul_of_nonneg_left hh hCE).trans_eq (by ring)
  let Q := 1+1/((N : ℝ)^2*(H.η N)^3)
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have hscale : 1 ≤ δ^2*Q := one_le_mul_of_one_le_of_one_le honesq hQ
  have hpow : δ^2 ≤ δ^2*Q := le_mul_of_one_le_right (sq_nonneg _) hQ
  have hden : 1/((N : ℝ)^2*(H.η N)^3) ≤ δ^2*Q := by
    apply le_trans (by dsimp [Q]; linarith : 1/((N : ℝ)^2*(H.η N)^3) ≤ Q)
    exact le_mul_of_one_le_left (zero_le_one.trans hQ) honesq
  have hprod := lower_source_scale_with_boundary hNr hη hηone hNη hδ hB hB₀ hB₁ hCE herror houtput
  have ha (i : Fin n) : H.leading N i ≤ cA*(H.η N+H.ε N) := by
    have hcoeff : 2*CK*H.ε N+H.η N*‖distinguished d‖ ≤
        (2*CK+‖distinguished d‖)*(H.η N+H.ε N) := by
      nlinarith only [mul_nonneg hCK hη.le,mul_nonneg (norm_nonneg (distinguished d)) hε]
    dsimp [leading,WignerInput.projectedSourceLeading]
    calc
      _ ≤ P₀*((2*CK+‖distinguished d‖)*(H.η N+H.ε N))*H.A := by gcongr; exact hφ N i
      _ = _ := by dsimp [cA]; ring
  have hs (i : Fin n) : H.lowerSource N i ≤ cs*(δ^2*Q) := by
    have hb : ‖H.functionalMap N i‖*‖(T N i).Ba‖*(‖H.Mt N i‖+H.ε N) ≤ cb*δ^2 := by
      calc
        _ ≤ P₀*Bmax*(Mmax+2*CE*δ) := by gcongr; exact hφ N i; exact hBa N i; exact hMt N i
        _ ≤ P₀*Bmax*((Mmax+2*CE)*δ^2) := by
          gcongr
          nlinarith only [mul_le_mul_of_nonneg_left honesq hMmax,
            mul_le_mul_of_nonneg_left hδsq (show 0 ≤ 2*CE by positivity)]
        _ = _ := by dsimp [cb]; ring
    unfold lowerSource
    calc
      _ ≤ cb*δ^2+(cA*(H.η N+H.ε N))*H.B N := add_le_add hb (mul_le_mul_of_nonneg_right (ha i) hB)
      _ = cb*δ^2+cA*((H.η N+H.ε N)*H.B N) := by ring
      _ ≤ cb*δ^2+cA*(((1+CE)*(2*B₀+2*B₁))*δ^2*Q) := add_le_add_left (mul_le_mul_of_nonneg_left hprod hcA) _
      _ ≤ cb*(δ^2*Q)+cA*(((1+CE)*(2*B₀+2*B₁))*δ^2*Q) := by gcongr
      _ = _ := by dsimp [cs]; ring
  have hd (i : Fin n) : H.second N i ≤ cd*(δ^2*Q) := by
    have hh : H.second N i ≤ cd*δ^2*(1/((N : ℝ)^2*(H.η N)^3)) := by
      dsimp [second,cd]
      rw [mul_one_div]
      calc
        _≤(8*(k:ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
          P₀*‖internalTraceFunctional d‖*H.K^2*(1+2*m*n)*δ*δ)/((N:ℝ)^2*(H.η N)^3) := by
          gcongr
          exact hφ N i
        _=_ := by ring
    apply hh.trans
    have hdenQ : 1/((N:ℝ)^2*(H.η N)^3)≤Q := by dsimp [Q]; linarith
    exact (mul_le_mul_of_nonneg_left hdenQ (mul_nonneg hcd (sq_nonneg _))).trans_eq (by ring)
  have hhL : H.higherLower N ≤ Ch*(δ^2*Q) := by
    unfold higherLower
    calc
      _ ≤ Ch*δ/((N : ℝ)^2*(H.η N)^3) := div_le_div_of_nonneg_right hcut (by positivity)
      _ = Ch*(δ*(1/((N : ℝ)^2*(H.η N)^3))) := by ring
      _ ≤ Ch*(δ^2*Q) := by
        gcongr
        dsimp [Q]; linarith
  have hhS (i : Fin n) : H.halfSource N i ≤ ch*δ^2/((N : ℝ)*H.η N*Real.sqrt (H.η N)) := by
    unfold halfSource
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _≤2*P₀*(H.V+3)*CK*δ*δ := by
        dsimp [CK]
        gcongr
        exact hφ N i
      _=_ := by dsimp [ch]; ring
  have hhH : H.higherHalf N ≤ Ch*δ^2/((N : ℝ)*H.η N*Real.sqrt (H.η N)) :=
    div_le_div_of_nonneg_right (hcut.trans (mul_le_mul_of_nonneg_left hδsq hCh)) (by positivity)
  constructor
  · unfold totalLower
    calc
      _ ≤ 1+∑ _i : Fin n, (cs+cd+Ch)*(δ^2*Q) := by
        gcongr with i
        simpa only [add_mul] using add_le_add (add_le_add (hs i) (hd i)) hhL
      _ = 1+(n : ℝ)*(cs+cd+Ch)*(δ^2*Q) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
      _ ≤ (1+(n : ℝ)*(cs+cd+Ch))*(δ^2*Q)  := by nlinarith only [hscale]
      _ ≤ C*(δ^2*Q) := by
        gcongr
        dsimp [C]
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (add_nonneg hch hCh)]
      _ = _ := by dsimp [Q]; ring
  · unfold totalHalf
    calc
      _ ≤ ∑ _i : Fin n, (ch+Ch)*δ^2/((N : ℝ)*H.η N*Real.sqrt (H.η N)) := by
        apply Finset.sum_le_sum
        intro i _
        exact (add_le_add (hhS i) hhH).trans_eq (by ring)
      _ = ((n : ℝ)*(ch+Ch))*δ^2/((N : ℝ)*H.η N*Real.sqrt (H.η N)) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
      _ ≤ _ := by
        gcongr
        dsimp [C]
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (add_nonneg (add_nonneg hcs hcd) hCh)]

end VariableActualMomentEvent
end PolynomialWigner
