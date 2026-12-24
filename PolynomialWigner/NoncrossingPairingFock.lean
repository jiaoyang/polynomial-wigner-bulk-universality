import PolynomialWigner.NoncrossingPairingCount

/-! The number of actual color-compatible noncrossing pairings equals the
moment of the concrete semicircular Fock operators. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace NoncrossingPairing

/-- Wick's noncrossing pairing formula for the actual Fock family. -/
theorem card_colored_eq_wordMoment {k n : ℕ} (c : Fin n → Fin k) :
    (Fintype.card (Colored c) : ℂ)=Fock.wordMoment (List.ofFn c) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [card_colored_zero,List.ofFn_zero,Fock.wordMoment_nil,Nat.cast_one]
    | succ n =>
      rw [card_colored_succ,Fock.wordMoment_ofFn_succ,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · rw [Nat.cast_mul,ih j.val (by omega),ih (n-(j.val+1)) (by omega)]
      · simp

/-- The direct subtype formulation used by the leading Wigner walk count. -/
theorem card_compatible_eq_wordMoment {k n : ℕ} (c : Fin n → Fin k) :
    (Fintype.card {P : NoncrossingPairing n // ∀i,c (P.mate i)=c i} : ℂ)=
      Fock.wordMoment (List.ofFn c) := by
  let e : {P : NoncrossingPairing n // ∀i,c (P.mate i)=c i} ≃ Colored c := Equiv.refl _
  rw [Fintype.card_congr e]
  exact card_colored_eq_wordMoment c

end NoncrossingPairing
end PolynomialWigner
