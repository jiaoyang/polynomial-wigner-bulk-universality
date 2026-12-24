import PolynomialWigner.RegularWordCutInput

/-! The article's scaled derivative estimates from the actual ordinary words. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The two cases of the actual coefficient square-sum estimate (3.44). -/
theorem actualCoefficientDerivative_square_scale {k d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (n η Z M K Q₂ E₂ Q₃ E₃ C : ℝ)
    (hn : 1 ≤ n) (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hZ : 0 ≤ Z)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hwords : RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃)
    (hCi : 8*(k : ℝ)*(‖φ‖*K)^2*E₂ ≤ C^2)
    (hCr : 32*(k : ℝ)*(Pencil.coefficientCutConstant M K ‖φ‖ q)^2*E₂ ≤ C^2) :
    (∑ v, ‖actualCoefficientDerivative P p hP T φ q z v‖^2) ≤
      (C*Real.sqrt Z/η*initialSquareGain n (q.1+q.2=0))^2 := by
  by_cases hq : q.1+q.2=0
  · have heq : q=(0,0) := by apply Prod.ext <;> dsimp only <;> omega
    subst q
    simp only [initialSquareGain,if_pos (by omega : (0 : ℕ)+0=0)]
    apply (actualCoefficientDerivative_zero_square_sum P p hP T φ z K hKs).trans
    simpa only [pow_one] using initial_full_cut_scale N 1 n η Z (8*k) E₂ (‖φ‖*K) C _
      hn hnN hη hZ (by positivity) (by simpa only [pow_one] using hwords.pair_energy) hCi
  · simp only [initialSquareGain,if_neg hq,mul_one]
    apply (actualCoefficientDerivative_square_sum P p hP T φ q z M K hM hK hKs hwords.single).trans
    simpa only [pow_one] using repeated_full_cut_scale N 1 n η Z (16*k) E₂
      (Pencil.coefficientCutConstant M K ‖φ‖ q) C _ hn hnN hη hZ (by positivity)
      (by unfold physicalBlockEnergy; positivity) (by simpa only [pow_one] using hwords.pair_energy)
      (by nlinarith [hCr])

/-- The actual coefficient maximum estimate (3.43). -/
theorem actualCoefficientDerivative_max_scale {k d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ)
    (z : EntryIndex k N → ℂ) (n η Z M K Q₂ E₂ Q₃ E₃ C : ℝ)
    (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hKs : ∀ r, ‖P.K r‖ ≤ K) (hwords : RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃)
    (hC : 4*Pencil.coefficientCutConstant M K ‖φ‖ q*Q₂ ≤ C) (v : EntryIndex k N × Bool) :
    ‖actualCoefficientDerivative P p hP T φ q z v‖ ≤ C/(n^2*η) := by
  apply (actualCoefficientDerivative_max P p hP T φ q z M K (Q₂/η) hM hK hKs hwords.single
    hwords.pair_max v).trans
  have hh := maximum_full_cut_scale N 1 n η (4*Pencil.coefficientCutConstant M K ‖φ‖ q) Q₂ C hnN hη hC
  simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hh

/-- The two cases of the actual positive trace square-sum estimate (3.44). -/
theorem actualTraceDerivative_square_scale {k d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (q : ℕ × ℕ) (hq : 0 < q.1+q.2)
    (z : EntryIndex k N → ℂ) (n η Z M K Q₂ E₂ Q₃ E₃ C : ℝ)
    (hn : 1 ≤ n) (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hZ : 0 ≤ Z)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hQ₂ : 0 ≤ Q₂) (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hwords : RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃)
    (hCi : 32*(k : ℝ)*(‖internalTraceFunctional d‖*K)^2*E₃ ≤ C^2)
    (hCr : ∀ r : ℕ × ℕ, r.1+r.2 < q.1+q.2 →
      128*(k : ℝ)*(tripleCutConstant M K ‖internalTraceFunctional d‖ r)^2*(2*E₃+32*Q₂^2*E₂) ≤ C^2) :
    (∑ v, ‖actualTraceDerivative P p hP T q z v‖^2) ≤
      (C*Real.sqrt Z/η^2*initialSquareGain n (q.1+q.2=1))^2 := by
  by_cases hq1 : q.1+q.2=1
  · obtain ⟨b,r,he,hr⟩ := exists_raisedTraceOrder q hq
    have hr0 : r=(0,0) := by apply Prod.ext <;> dsimp only <;> omega
    subst r
    have heq : q=(if b then (0,1) else (1,0)) := by simpa only [raisedTraceOrder,Nat.zero_add] using he.symm
    simp only [initialSquareGain,if_pos hq1]
    rw [heq]
    apply (actualTraceDerivative_first_square_sum P p hP T b z K hKs).trans
    exact initial_full_cut_scale N 2 n η Z (8*k) (4*E₃) (‖internalTraceFunctional d‖*K) C _
      hn hnN hη hZ (by positivity) hwords.first_energy (by nlinarith [hCi])
  · obtain ⟨b,r,he,hr⟩ := exists_raisedTraceOrder q hq
    simp only [initialSquareGain,if_neg hq1,mul_one]
    rw [←he]
    apply (actualTraceDerivative_square_sum P p hP T b r z M K (Q₂/η) hM hK hKs
      (div_nonneg hQ₂ hη.le) hwords.single (fun w => hwords.cyclic_pair_max w false)).trans
    apply repeated_full_cut_scale N 2 n η Z (64*k) (2*E₃+32*Q₂^2*E₂)
      (tripleCutConstant M K ‖internalTraceFunctional d‖ r) C _ hn hnN hη hZ (by positivity)
      (by unfold physicalBlockEnergy; positivity) (hwords.higher_energy hη)
    nlinarith [hCr r (by omega)]

/-- The actual positive trace maximum estimate (3.43). -/
theorem actualTraceDerivative_max_scale {k d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (q : ℕ × ℕ) (hq : 0 < q.1+q.2)
    (z : EntryIndex k N → ℂ) (n η Z M K Q₂ E₂ Q₃ E₃ C : ℝ)
    (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hKs : ∀ r, ‖P.K r‖ ≤ K) (hwords : RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃)
    (hC : ∀ r : ℕ × ℕ, r.1+r.2 < q.1+q.2 →
      tripleCutConstant M K ‖internalTraceFunctional d‖ r*(8*Q₃+32*Q₂^2) ≤ C)
    (v : EntryIndex k N × Bool) :
    ‖actualTraceDerivative P p hP T q z v‖ ≤ C/(n^2*η^2) := by
  obtain ⟨b,r,he,hr⟩ := exists_raisedTraceOrder q hq
  rw [←he]
  apply (actualTraceDerivative_max P p hP T b r z M K (Q₂/η) (Q₃/η^2) hM hK hKs hwords.single
    hwords.cyclic_pair_max hwords.cyclic_triple_max v).trans
  calc
    _ = (N : ℝ)⁻¹*tripleCutConstant M K ‖internalTraceFunctional d‖ r*((8*Q₃+32*Q₂^2)/η^2) := by
      field_simp <;> ring
    _ ≤ _ := maximum_full_cut_scale N 2 n η _ _ C hnN hη (hC r (by omega))

end PolynomialWigner
