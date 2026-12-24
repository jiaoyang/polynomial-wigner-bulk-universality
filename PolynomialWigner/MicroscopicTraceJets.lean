import PolynomialWigner.ActualSingleResolventJets
import PolynomialWigner.StochasticArithmetic

/-! The two derivative scales in Lemma 4.3: an inserted fixed-support entry
direction gives N⁻¹, whereas a normalized physical scalar trace gives one. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

namespace SupportedResolventWord

theorem boundConstant_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {M : ℕ → Ω → ℝ} (hM : StochasticallyDominated μ M (fun _ => 1))
    (D : ℝ) (e : SupportedResolventWord) :
    StochasticallyDominated μ (fun N ω => boundConstant (M N ω) D e) (fun _ => 1) := by
  induction e with
  | zero => exact stochasticallyDominated_const 0
  | single b => exact hM
  | regular => exact stochasticallyDominated_const 1
  | add e f he hf => exact he.add_one_scale hf
  | join b e f he hf =>
    have hh := (he.mul hf).const_mul D
    simpa only [boundConstant,one_mul,mul_assoc] using hh

end SupportedResolventWord

section Trace
variable {n : Type*} [Fintype n] [DecidableEq n]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def normalizedFullTracePairing (N : ℕ) (U : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  (((N:ℂ)⁻¹ • ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ U))).restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem normalizedFullTracePairing_apply (N : ℕ) (U T : Matrix n n ℂ) :
    normalizedFullTracePairing N U T=(N:ℂ)⁻¹*Matrix.trace (U*T) := rfl

theorem supported_entry_norm_sum_le (U : Matrix n n ℂ) (S : Finset n) {K : ℝ}
    (hK : 0≤K) (hU : ∀ i j, i∉S ∨ j∉S → U i j=0)
    (hUb : ∀ i j, ‖U i j‖≤K) : (∑ i,∑ j,‖U i j‖)≤(S.card:ℝ)^2*K := by
  have he : (∑ i,∑ j,‖U i j‖)=∑ i∈S,∑ j∈S,‖U i j‖ := by
    apply Eq.trans (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    · apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [hU i j (Or.inr hj),norm_zero])).symm
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [hU i j (Or.inl hi),norm_zero]
  rw [he]
  calc
    _ ≤ ∑ _i∈S,∑ _j∈S,K := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hUb i j
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem normalizedFullTracePairing_supported_bound (N : ℕ) (U T : Matrix n n ℂ)
    (S : Finset n) {K A : ℝ} (hK : 0≤K) (hA : 0≤A)
    (hU : ∀ i j, i∉S ∨ j∉S → U i j=0)
    (hUb : ∀ i j, ‖U i j‖≤K) (hT : ∀ i j, ‖T i j‖≤A) :
    ‖normalizedFullTracePairing N U T‖≤((S.card:ℝ)^2*K)/(N:ℝ)*A := by
  rw [normalizedFullTracePairing_apply,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left
    (norm_trace_pairing_le U T ((S.card:ℝ)^2*K) A
      (supported_entry_norm_sum_le U S hK hU hUb) hA hT) (by positivity)).trans_eq
  ring

end Trace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

/-- Every actual mixed derivative of the entry coefficient τ_N(A_αG) has
its original N⁻¹ factor, including diagonal entry coordinates. -/
theorem microscopic_entry_trace_jet_bound
    (p : NCPolynomial k) (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (a : EntryIndex k N) (b : Bool) (y₀ : OtherEntry a → ℂ)
    (M K : ℝ) (hM : 0≤M) (hK : 0≤K)
    (hKentries : ∀ r i j, ‖P.K r i j‖≤K) (q : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ i j, ‖((P.evaluate z
      (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩:ℂ) y₀)))⁻¹) i j‖≤M) :
    ‖(P.hermitianSingleResolventJet p hP z hz a y₀
      (normalizedFullTracePairing N (P.actualHermitianDirections a b))).value q x y‖≤
      ((((2*(d+1):ℕ):ℝ)^2*(2*K))/(N:ℝ))*
        SupportedResolventWord.boundConstant M (((2*(d+1):ℕ):ℝ)^2*(2*K))
          (SupportedResolventWord.mixedSingle q) := by
  apply P.hermitianSingleResolventJet_bound p hP z hz a y₀ _ M K _ hM hK (by positivity)
    _ hKentries q x y hG
  intro T A hA hT
  have hUb (i j : Fin (d+1) × Fin N) : ‖P.actualHermitianDirections a b i j‖≤2*K :=
    (P.actualHermitianDirections_entry_le a b i j).trans
      (mul_le_mul_of_nonneg_left (hKentries a.1 i.1 j.1) (by norm_num))
  have hh := normalizedFullTracePairing_supported_bound N (P.actualHermitianDirections a b) T
    (actualEntrySupport (d:=d) a) (by positivity) hA
    (P.actualHermitianDirections_supported a b) hUb hT
  apply hh.trans
  have hc : ((actualEntrySupport (d:=d) a).card:ℝ)≤((2*(d+1):ℕ):ℝ) := by
    exact_mod_cast actualEntrySupport_card_le (d:=d) a
  gcongr

/-- The actual normalized projected one-resolvent trace and every mixed
entry derivative have dimension-independent bounds. -/
theorem microscopic_projected_trace_jet_bound
    (p : NCPolynomial k) (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ) (B : InternalMatrix d)
    (M K : ℝ) (hM : 0≤M) (hK : 0≤K) (hN : 0<N)
    (hKentries : ∀ r i j, ‖P.K r i j‖≤K) (q : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ i j, ‖((P.evaluate z
      (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩:ℂ) y₀)))⁻¹) i j‖≤M) :
    ‖(P.hermitianSingleResolventJet p hP z hz a y₀
      (projectedPhysicalTrace (N:ℂ)⁻¹ B)).value q x y‖≤
      (∑ i,∑ j,‖B i j‖)*
        SupportedResolventWord.boundConstant M (((2*(d+1):ℕ):ℝ)^2*(2*K))
          (SupportedResolventWord.mixedSingle q) := by
  exact P.hermitianSingleResolventJet_bound p hP z hz a y₀ _ M K _ hM hK
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun T A hA hT => projectedPhysicalTrace_entry_bound N hN B T A hA hT)
    hKentries q x y hG

end Pencil
end PolynomialWigner
