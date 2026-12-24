import PolynomialWigner.ActualCoefficientSquareSums
import PolynomialWigner.HigherCumulants

/-!
# The actual second coefficient derivatives and the odd-switch gain

Three real or imaginary entry directions expand into eight oriented cuts.
Each of the six second-derivative words contains one regular block and two
single resolvents. Their closed three-switch trace forces either the regular
block or a single resolvent off diagonal.
-/
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 150000
namespace PolynomialWigner

section ThreeDirections
variable {n A : Type*} [Fintype n] [DecidableEq n] [NormedRing A]

/-- Two oriented physical switches with arbitrary internal coefficients. -/
def twoSwitchDirection (i j : n) (K : Bool → A) : Matrix n n A :=
  ∑ b : Bool, Matrix.stdBasisMatrix (twoSite i j b) (twoSite i j (!b)) (K b)

theorem norm_trace_three_oriented_directions_le (i j : n) (b₀ b₁ b₂ : Bool)
    (K₀ K₁ K₂ : A) (A₀ A₁ A₂ : Matrix n n A) (K P : ℝ)
    (hK : 0 ≤ K) (h₀ : ‖K₀‖ ≤ K) (h₁ : ‖K₁‖ ≤ K) (h₂ : ‖K₂‖ ≤ K)
    (hP : ‖A₀ (twoSite i j (!b₀)) (twoSite i j b₁)‖ *
      ‖A₁ (twoSite i j (!b₁)) (twoSite i j b₂)‖ *
      ‖A₂ (twoSite i j (!b₂)) (twoSite i j b₀)‖ ≤ P) :
    ‖Matrix.trace (Matrix.stdBasisMatrix (twoSite i j b₀) (twoSite i j (!b₀)) K₀ *
      A₀ * Matrix.stdBasisMatrix (twoSite i j b₁) (twoSite i j (!b₁)) K₁ *
      A₁ * Matrix.stdBasisMatrix (twoSite i j b₂) (twoSite i j (!b₂)) K₂ * A₂)‖ ≤ K^3*P := by
  have hh := norm_trace_direction_chain_le (twoSite i j b₀) (twoSite i j (!b₀)) K₀ A₂
    [(A₀,twoSite i j b₁,twoSite i j (!b₁),K₁),
     (A₁,twoSite i j b₂,twoSite i j (!b₂),K₂)]
  simp only [directionTail,cutNorm,mul_one,mul_assoc] at hh
  simp only [mul_assoc]
  apply hh.trans
  calc
    _ ≤ K * (‖A₀ (twoSite i j (!b₀)) (twoSite i j b₁)‖ *
      (K * (‖A₁ (twoSite i j (!b₁)) (twoSite i j b₂)‖ *
      (K * ‖A₂ (twoSite i j (!b₂)) (twoSite i j b₀)‖)))) := by gcongr
    _ = K^3 * (‖A₀ (twoSite i j (!b₀)) (twoSite i j b₁)‖ *
      ‖A₁ (twoSite i j (!b₁)) (twoSite i j b₂)‖ *
      ‖A₂ (twoSite i j (!b₂)) (twoSite i j b₀)‖) := by ring
    _ ≤ K^3*P := mul_le_mul_of_nonneg_left hP (pow_nonneg hK _)

private theorem norm_bool_triple_sum_le {E : Type*} [SeminormedAddCommGroup E]
    (f : Bool → Bool → Bool → E) (C : ℝ) (h : ∀ a b c, ‖f a b c‖ ≤ C) :
    ‖∑ a, ∑ b, ∑ c, f a b c‖ ≤ 8*C := by
  apply (norm_sum_le _ _).trans
  calc
    (∑ a, ‖∑ b, ∑ c, f a b c‖) ≤ ∑ _a : Bool, ∑ _b : Bool, ∑ _c : Bool, C := by
      apply Finset.sum_le_sum
      intro a _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b _
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun c _ => h a b c)
    _ = _ := by simp only [Fintype.sum_bool]; ring

/-- The eight actual orientation terms cost only the fixed factor eight. -/
theorem norm_trace_three_switch_directions_le (i j : n) (K₀ K₁ K₂ : Bool → A)
    (A₀ A₁ A₂ : Matrix n n A) (K P : ℝ) (hK : 0 ≤ K)
    (h₀ : ∀ b, ‖K₀ b‖ ≤ K) (h₁ : ∀ b, ‖K₁ b‖ ≤ K) (h₂ : ∀ b, ‖K₂ b‖ ≤ K)
    (hP : ∀ b₀ b₁ b₂ : Bool,
      ‖A₀ (twoSite i j (!b₀)) (twoSite i j b₁)‖ *
      ‖A₁ (twoSite i j (!b₁)) (twoSite i j b₂)‖ *
      ‖A₂ (twoSite i j (!b₂)) (twoSite i j b₀)‖ ≤ P) :
    ‖Matrix.trace (twoSwitchDirection i j K₀ * A₀ * twoSwitchDirection i j K₁ *
      A₁ * twoSwitchDirection i j K₂ * A₂)‖ ≤ 8*K^3*P := by
  simp only [twoSwitchDirection,Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum]
  have hh := norm_bool_triple_sum_le
    (fun b₂ b₁ b₀ => Matrix.trace
      (Matrix.stdBasisMatrix (twoSite i j b₀) (twoSite i j (!b₀)) (K₀ b₀) * A₀ *
       Matrix.stdBasisMatrix (twoSite i j b₁) (twoSite i j (!b₁)) (K₁ b₁) * A₁ *
       Matrix.stdBasisMatrix (twoSite i j b₂) (twoSite i j (!b₂)) (K₂ b₂) * A₂))
    (K^3*P) (fun b₂ b₁ b₀ => norm_trace_three_oriented_directions_le i j b₀ b₁ b₂
      _ _ _ _ _ _ K P hK (h₀ _) (h₁ _) (h₂ _) (hP _ _ _))
  exact hh.trans_eq (by ring)

end ThreeDirections

section CoordinateSwitches
variable {k N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The two orientation coefficients of a real or imaginary direction. -/
def coordinateSwitchBlock (K : A) (b o : Bool) : A :=
  if b then (if o then -Complex.I else Complex.I) • K else K

theorem norm_coordinateSwitchBlock (K : A) (b o : Bool) :
    ‖coordinateSwitchBlock K b o‖ = ‖K‖ := by
  cases b <;> cases o <;> simp [coordinateSwitchBlock,norm_smul]

theorem physicalEntryDirection_eq_twoSwitch (K : Fin k → A) (a : EntryIndex k N)
    (ha : a.2.1.1 ≠ a.2.1.2) (b : Bool) :
    physicalEntryDirection K a b =
      twoSwitchDirection a.2.1.1 a.2.1.2 (coordinateSwitchBlock (K a.1) b) := by
  unfold physicalEntryDirection
  rw [if_neg ha]
  cases b <;>
    simp [twoSwitchDirection,Fintype.sum_bool,twoSite,coordinateSwitchBlock,
      realCoordinate,imaginaryCoordinate,smul_sub,add_comm,
      sub_eq_add_neg]
  apply Matrix.ext
  intro i j
  simp [Matrix.stdBasisMatrix]
  split_ifs <;> simp_all

/-- Exact eight-orientation expansion applied to the actual coordinate directions. -/
theorem norm_trace_three_physical_directions_le (K₀ : Fin k → A) (a : EntryIndex k N)
    (ha : a.2.1.1 ≠ a.2.1.2) (b₀ b₁ b₂ : Bool) (A₀ A₁ A₂ : Matrix (Fin N) (Fin N) A)
    (K P : ℝ) (hK : 0 ≤ K) (hKa : ‖K₀ a.1‖ ≤ K)
    (hP : ∀ o₀ o₁ o₂ : Bool,
      ‖A₀ (twoSite a.2.1.1 a.2.1.2 (!o₀)) (twoSite a.2.1.1 a.2.1.2 o₁)‖ *
      ‖A₁ (twoSite a.2.1.1 a.2.1.2 (!o₁)) (twoSite a.2.1.1 a.2.1.2 o₂)‖ *
      ‖A₂ (twoSite a.2.1.1 a.2.1.2 (!o₂)) (twoSite a.2.1.1 a.2.1.2 o₀)‖ ≤ P) :
    ‖Matrix.trace (physicalEntryDirection K₀ a b₀ * A₀ * physicalEntryDirection K₀ a b₁ *
      A₁ * physicalEntryDirection K₀ a b₂ * A₂)‖ ≤ 8*K^3*P := by
  simp only [physicalEntryDirection_eq_twoSwitch K₀ a ha]
  exact norm_trace_three_switch_directions_le _ _ _ _ _ _ _ _ K P hK
    (fun _ => (norm_coordinateSwitchBlock _ _ _).le.trans hKa)
    (fun _ => (norm_coordinateSwitchBlock _ _ _).le.trans hKa)
    (fun _ => (norm_coordinateSwitchBlock _ _ _).le.trans hKa) hP

end CoordinateSwitches

section ParityWeights
variable {n A : Type*} [NormedRing A]

/-- The two alternatives retained by odd-switch parity. -/
def thirdCumulantParityWeight (Y : Matrix n n A) (M δ : ℝ) (i j : n) : ℝ :=
  M^2*(‖Y i j‖+‖Y j i‖)+M*δ*(‖Y i i‖+‖Y j j‖)

theorem thirdCumulantParityWeight_nonneg (Y : Matrix n n A) (M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (i j : n) : 0 ≤ thirdCumulantParityWeight Y M δ i j := by
  unfold thirdCumulantParityWeight
  positivity

end ParityWeights

section PhysicalParity
variable {k N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The regular block may occur at any of the three positions in the cut. -/
theorem norm_trace_three_physical_directions_parity (K₀ : Fin k → A) (a : EntryIndex k N)
    (ha : a.2.1.1 ≠ a.2.1.2) (b₀ b₁ b₂ : Bool) (Y G H : Matrix (Fin N) (Fin N) A)
    (K M δ : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hKa : ‖K₀ a.1‖ ≤ K)
    (hG : ∀ i j, ‖G i j‖ ≤ M) (hH : ∀ i j, ‖H i j‖ ≤ M)
    (hGo : ∀ i j, i ≠ j → ‖G i j‖ ≤ δ) (hHo : ∀ i j, i ≠ j → ‖H i j‖ ≤ δ) :
    let U := physicalEntryDirection K₀ a
    let C := 8*K^3*thirdCumulantParityWeight Y M δ a.2.1.1 a.2.1.2
    ‖Matrix.trace (U b₀*Y*U b₁*G*U b₂*H)‖ ≤ C ∧
    ‖Matrix.trace (U b₀*G*U b₁*Y*U b₂*H)‖ ≤ C ∧
    ‖Matrix.trace (U b₀*G*U b₁*H*U b₂*Y)‖ ≤ C := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply norm_trace_three_physical_directions_le K₀ a ha b₀ b₁ b₂ Y G H K _ hK hKa
    intro o₀ o₁ o₂
    exact three_switch_block_norm_bound Y G H _ _ ha o₀ o₁ o₂ M δ hM hδ hG hH hGo hHo
  · apply norm_trace_three_physical_directions_le K₀ a ha b₀ b₁ b₂ G Y H K _ hK hKa
    intro o₀ o₁ o₂
    have hh := three_switch_block_norm_bound Y H G _ _ ha o₁ o₂ o₀ M δ hM hδ hH hG hHo hGo
    convert hh using 1 <;> ring
  · apply norm_trace_three_physical_directions_le K₀ a ha b₀ b₁ b₂ G H Y K _ hK hKa
    intro o₀ o₁ o₂
    have hh := three_switch_block_norm_bound Y G H _ _ ha o₂ o₀ o₁ M δ hM hδ hG hH hGo hHo
    convert hh using 1 <;> ring

end PhysicalParity

namespace SupportedResolventWord

/-- Two actual product rules give precisely these six words. -/
theorem eval_second_differentiate {A : Type*} [Semiring A] (G : Bool → A)
    (Y : A) (U : Bool → A) (b c : Bool) :
    eval G Y U (differentiate c (differentiate b .regular)) =
      G false*U c*G false*U b*Y + G false*U b*G false*U c*Y +
      G false*U b*Y*U c*G true + G false*U c*Y*U b*G true +
      Y*U c*G true*U b*G true + Y*U b*G true*U c*G true := by
  simp only [differentiate,eval,mul_add,add_mul,mul_assoc]
  ac_rfl

end SupportedResolventWord

section SecondDerivativeParity
variable {k N : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- All six genuine derivative words satisfy the same parity gain. -/
theorem norm_second_regular_trace_parity (K₀ : Fin k → A) (a : EntryIndex k N)
    (ha : a.2.1.1 ≠ a.2.1.2) (b₀ b₁ b₂ : Bool)
    (Y : Matrix (Fin N) (Fin N) A) (G : Bool → Matrix (Fin N) (Fin N) A)
    (K M δ : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hKa : ‖K₀ a.1‖ ≤ K)
    (hG : ∀ s i j, ‖G s i j‖ ≤ M) (hGo : ∀ s i j, i ≠ j → ‖G s i j‖ ≤ δ) :
    ‖Matrix.trace (physicalEntryDirection K₀ a b₀ * SupportedResolventWord.eval G Y
      (physicalEntryDirection K₀ a) (SupportedResolventWord.differentiate b₂
        (SupportedResolventWord.differentiate b₁ .regular)))‖ ≤
      48*K^3*thirdCumulantParityWeight Y M δ a.2.1.1 a.2.1.2 := by
  let U := physicalEntryDirection K₀ a
  let C := 8*K^3*thirdCumulantParityWeight Y M δ a.2.1.1 a.2.1.2
  have hb (c₀ c₁ c₂ s t : Bool) := norm_trace_three_physical_directions_parity K₀ a ha c₀ c₁ c₂
    Y (G s) (G t) K M δ hK hM hδ hKa (hG s) (hG t) (hGo s) (hGo t)
  have h1 : ‖Matrix.trace (U b₀*G false*U b₂*G false*U b₁*Y)‖ ≤ C :=
    (hb b₀ b₂ b₁ false false).2.2
  have h2 : ‖Matrix.trace (U b₀*G false*U b₁*G false*U b₂*Y)‖ ≤ C :=
    (hb b₀ b₁ b₂ false false).2.2
  have h3 : ‖Matrix.trace (U b₀*G false*U b₁*Y*U b₂*G true)‖ ≤ C :=
    (hb b₀ b₁ b₂ false true).2.1
  have h4 : ‖Matrix.trace (U b₀*G false*U b₂*Y*U b₁*G true)‖ ≤ C :=
    (hb b₀ b₂ b₁ false true).2.1
  have h5 : ‖Matrix.trace (U b₀*Y*U b₂*G true*U b₁*G true)‖ ≤ C :=
    (hb b₀ b₂ b₁ true true).1
  have h6 : ‖Matrix.trace (U b₀*Y*U b₁*G true*U b₂*G true)‖ ≤ C :=
    (hb b₀ b₁ b₂ true true).1
  have hadd (x₁ x₂ x₃ x₄ x₅ x₆ : A)
      (C : ℝ) (h₁ : ‖x₁‖ ≤ C) (h₂ : ‖x₂‖ ≤ C) (h₃ : ‖x₃‖ ≤ C)
      (h₄ : ‖x₄‖ ≤ C) (h₅ : ‖x₅‖ ≤ C) (h₆ : ‖x₆‖ ≤ C) :
      ‖x₁+x₂+x₃+x₄+x₅+x₆‖ ≤ 6*C := by
    have a := norm_add_le x₁ x₂
    have b := norm_add_le (x₁+x₂) x₃
    have c := norm_add_le (x₁+x₂+x₃) x₄
    have d := norm_add_le (x₁+x₂+x₃+x₄) x₅
    have e := norm_add_le (x₁+x₂+x₃+x₄+x₅) x₆
    linarith
  rw [SupportedResolventWord.eval_second_differentiate]
  simp only [mul_add,Matrix.trace_add,← mul_assoc]
  have hh := hadd
    (Matrix.trace (U b₀*G false*U b₂*G false*U b₁*Y))
    (Matrix.trace (U b₀*G false*U b₁*G false*U b₂*Y))
    (Matrix.trace (U b₀*G false*U b₁*Y*U b₂*G true))
    (Matrix.trace (U b₀*G false*U b₂*Y*U b₁*G true))
    (Matrix.trace (U b₀*Y*U b₂*G true*U b₁*G true))
    (Matrix.trace (U b₀*Y*U b₁*G true*U b₂*G true)) C h1 h2 h3 h4 h5 h6
  exact hh.trans_eq (by dsimp [C]; ring)

end SecondDerivativeParity

namespace SupportedResolventWord

/-- Every mixed second derivative is one of the three actual two-step words. -/
theorem mixedRegular_of_order_two (q : ℕ × ℕ) (hq : q.1+q.2=2) :
    ∃ b c : Bool, mixedRegular q = differentiate c (differentiate b .regular) := by
  rcases q with ⟨r,s⟩
  have hh : (r=2 ∧ s=0) ∨ (r=1 ∧ s=1) ∨ (r=0 ∧ s=2) := by dsimp at hq; omega
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨false,false,rfl⟩
  · exact ⟨true,false,rfl⟩
  · exact ⟨true,true,rfl⟩

end SupportedResolventWord


/-- Finite physical-pair summation of an actual parity cut, including
arbitrary complex cumulant coefficients. -/
theorem weighted_third_cumulant_parity_bound {n A : Type*} [Fintype n] [NormedRing A]
    (Y : Matrix n n A) (F κ : Matrix n n ℂ) (Cκ C M δ t : ℝ)
    (hCκ : 0 ≤ Cκ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hcard : (Fintype.card n : ℝ) ≤ t^2)
    (hκ : ∀ i j, ‖κ i j‖ ≤ Cκ)
    (hF : ∀ i j, ‖F i j‖ ≤ C*thirdCumulantParityWeight Y M δ i j) :
    ‖∑ i, ∑ j, κ i j*F i j‖ ≤
      Cκ*C*(2*M^2*t^2+2*M*δ*t^3)*Real.sqrt (physicalBlockEnergy Y) := by
  have hp := third_cumulant_parity_sum_bound Y t M δ ht hM hδ hcard
  calc
    _ ≤ ∑ i, ∑ j, ‖κ i j*F i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i, ∑ j, Cκ*(C*thirdCumulantParityWeight Y M δ i j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hκ i j) (hF i j) (norm_nonneg _) hCκ
    _ = Cκ*C*(∑ i, ∑ j, thirdCumulantParityWeight Y M δ i j) := by
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ Cκ*C*((2*M^2*t^2+2*M*δ*t^3)*Real.sqrt (physicalBlockEnergy Y)) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hCκ hC)
    _ = _ := by ring

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

/-- The third-cumulant cut bound for the actual second coefficient jet,
with an explicit constant independent of physical dimension. -/
theorem physicalCoefficientJet_third_cumulant_bound (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (a : EntryIndex k N)
    (ha : a.2.1.1 ≠ a.2.1.2) (b : Bool) (y : OtherEntry a → ℂ)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (hq : q.1+q.2=2) (x : ℂ)
    (K M δ : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hKa : ‖P.K a.1‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries (replaceEntry a x y)) i j‖ ≤ M)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries (replaceEntry a x y)) i j‖ ≤ δ) :
    ‖(P.physicalCoefficientJet p hP zs zt hs ht a b y B φ).value q x.re x.im‖ ≤
      ((N : ℝ)⁻¹*(48*‖φ‖*K^3))*thirdCumulantParityWeight
        (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries (replaceEntry a x y)) B)
        M δ a.2.1.1 a.2.1.2 := by
  obtain ⟨c,e,hq⟩ := SupportedResolventWord.mixedRegular_of_order_two q hq
  rw [P.physicalCoefficientJet_supported,hq,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (φ.le_opNorm _) (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans
  have hh := norm_second_regular_trace_parity P.K a ha b c e
    (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries (replaceEntry a x y)) B)
    (fun s : Bool => P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries (replaceEntry a x y)))
    K M δ hK hM hδ hKa hG hGo
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg φ))
    (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans_eq (by ring)

/-- The order-two off-diagonal coefficient, at the original entry tuple. -/
theorem offDiagonalCoefficientDerivative_third_cumulant_bound
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (hq : q.1+q.2=2) (z : EntryIndex k N → ℂ)
    (K M δ : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hKr : ‖P.K r‖ ≤ K)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ δ) (i j : Fin N) :
    ‖P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖ ≤
      ((N : ℝ)⁻¹*(48*‖φ‖*K^3))*thirdCumulantParityWeight
        (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B) M δ i j := by
  by_cases hij : i < j
  · let a : EntryIndex k N := (r,⟨(i,j),hij.le⟩)
    have he : replaceEntry a (z a) (fun v : OtherEntry a => z v) = z :=
      replaceEntry_original (fun j z => z j) a z
    have hh := P.physicalCoefficientJet_third_cumulant_bound p hP zs zt hs ht a
      (ne_of_lt hij) b (fun v => z v) B φ q hq (z a) K M δ hK hM hδ hKr
      (by simpa only [he] using hG) (by simpa only [he] using hGo)
    simpa only [offDiagonalCoefficientDerivative,dif_pos hij,he] using hh
  · simp only [offDiagonalCoefficientDerivative,dif_neg hij,norm_zero]
    exact mul_nonneg (by positivity) (thirdCumulantParityWeight_nonneg _ M δ hM hδ _ _)


/-- The actual second coefficient derivatives, summed against uniformly
bounded third-cumulant coefficients over the independent upper entries. -/
theorem offDiagonalCoefficientDerivative_third_cumulant_sum
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (hq : q.1+q.2=2) (z : EntryIndex k N → ℂ)
    (κ : Matrix (Fin N) (Fin N) ℂ) (Cκ K M δ n : ℝ)
    (hCκ : 0 ≤ Cκ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hn : 0 ≤ n)
    (hcard : (N : ℝ) ≤ n^2) (hKr : ‖P.K r‖ ≤ K) (hκ : ∀ i j, ‖κ i j‖ ≤ Cκ)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ δ) :
    ‖∑ i, ∑ j, κ i j*P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖ ≤
      Cκ*((N : ℝ)⁻¹*(48*‖φ‖*K^3))*(2*M^2*n^2+2*M*δ*n^3)*
        Real.sqrt (physicalBlockEnergy
          (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) := by
  exact weighted_third_cumulant_parity_bound _ _ κ Cκ _ M δ n hCκ (by positivity)
    hM hδ hn (by simpa only [Fintype.card_fin] using hcard) hκ
    (P.offDiagonalCoefficientDerivative_third_cumulant_bound p hP zs zt hs ht r b B φ
      q hq z K M δ hK hM hδ hKr hG hGo)


/-- Substitution of the actual off-diagonal and regular-block estimates
proves the third-cumulant scale, without supplying a derivative estimate. -/
theorem offDiagonalCoefficientDerivative_third_cumulant_scale
    (p : NCPolynomial k) (hP : P.Realizes p)
    (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0) (r : Fin k) (b : Bool)
    (B : InternalMatrix d) (φ : InternalMatrix d →L[ℂ] ℂ)
    (q : ℕ × ℕ) (hq : q.1+q.2=2) (z : EntryIndex k N → ℂ)
    (κ : Matrix (Fin N) (Fin N) ℂ) (Cκ K M CG CY n η Z : ℝ)
    (hCκ : 0 ≤ Cκ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hCG : 0 ≤ CG) (hCY : 0 ≤ CY)
    (hn : 0 < n) (hN : (N : ℝ)=n^2) (hη : 0 < η) (hηone : η ≤ 1)
    (hKr : ‖P.K r‖ ≤ K) (hκ : ∀ i j, ‖κ i j‖ ≤ Cκ/n^3)
    (hG : ∀ (s : Bool) i j, ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ M)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then zt else zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ CG/(n*Real.sqrt η))
    (hY : Real.sqrt (physicalBlockEnergy
      (P.physicalTwoResolvent zs zt (hermitianMatricesFromEntries z) B)) ≤ CY*n/η*Real.sqrt Z) :
    ‖∑ i, ∑ j, κ i j*P.offDiagonalCoefficientDerivative p hP zs zt hs ht r b B φ q z i j‖ ≤
      (96*Cκ*‖φ‖*K^3*CY*(M^2+M*CG))*Real.sqrt Z/(n^2*η*Real.sqrt η) := by
  have hh := P.offDiagonalCoefficientDerivative_third_cumulant_sum p hP zs zt hs ht r b B φ
    q hq z κ (Cκ/n^3) K M (CG/(n*Real.sqrt η)) n (by positivity) hK hM (by positivity)
    hn.le hN.le hKr hκ hG hGo
  have he : (Cκ/n^3)*((N : ℝ)⁻¹*(48*‖φ‖*K^3)) = (Cκ*(48*‖φ‖*K^3))/n^5 := by
    rw [hN]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  rw [he] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left hY (by positivity)).trans
  exact (third_cumulant_scale_le n η Z (Cκ*(48*‖φ‖*K^3)) M CY CG hn hη hηone
    (by positivity) hCY).trans_eq (by ring)

end Pencil

end PolynomialWigner
