import PolynomialWigner.FluctuationStripSource
import PolynomialWigner.MinimalFluctuationControl
import PolynomialWigner.ConditionalInverseSource
import PolynomialWigner.PolynomialFamilyTails

/-! Optimal averaged conditional-inverse source tails for the actual canonical
minimal pencil. All minor estimates and rough moments come from the original
Wigner assumptions; the finite internal-entry union is proved here. -/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance minimalSourceMatrixMeasurable {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))
local instance minimalSourceMatrixBorel {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))
set_option maxHeartbeats 1000000
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P} {E : ℝ}
namespace FluctuationAnalyticControl
open FluctuationWord

 theorem averaged_entry_source_tail (C : FluctuationAnalyticControl W P D E)
    {p : NCPolynomial k} (hP : P.Realizes p)
    (α β : Fin (d+1)) {γ ε s : ℝ} (hγ : 0<γ) (hγone : γ≤1) (hε : 0<ε) (hs : 0<s) :
    ∀ᶠN : ℕ in atTop,∀z : ℂ,|z.re-E|≤C.width→((N+1:ℕ):ℝ)^(γ-1)≤|z.im|→|z.im|≤1→
      μ {ω | ((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*|z.im|)<
        ‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z (internalEntryAddHom α β)
          (W.entryTuple (N+1) ω)‖}≤ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) :=
  W.averaged_centered_inverse_strip_tail P D hP E C.width C.inverseBound C.inverseBound_pos.le
    C.minorLaw C.inverse_bound _ (continuous_internalEntryAddHom α β).measurable 1 (by norm_num)
    (fun A=>by
      change ‖A α β‖≤1*‖A‖
      simpa only [one_mul] using (Matrix.norm_entry_le_entrywise_sup_norm A : ‖A α β‖≤‖A‖))
    C.atomConstant C.atomConstant_nonneg C.atomPower C.atom_bound hγ hγone hε hs

/-- The optimal averaged source estimate, uniform for every deterministic
spectral parameter in the signed regular strip. -/
 theorem averaged_matrix_source_tail (C : FluctuationAnalyticControl W P D E)
    {p : NCPolynomial k} (hP : P.Realizes p)
    {γ ε s : ℝ} (hγ : 0<γ) (hγone : γ≤1) (hε : 0<ε) (hs : 0<s) :
    ∀ᶠN : ℕ in atTop,∀z : ℂ,|z.re-E|≤C.width→((N+1:ℕ):ℝ)^(γ-1)≤|z.im|→|z.im|≤1→
      μ {ω | ((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*|z.im|)<
        ‖blockVectorMean (fun i : Fin (N+1)=>W.centeredSchurInverse P z i ω)‖}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
  let κ := fun N : ℕ=>{z : ℂ // |z.re-E|≤C.width ∧ ((N+1:ℕ):ℝ)^(γ-1)≤|z.im| ∧ |z.im|≤1}
  let I := Fin (d+1) × Fin (d+1)
  let G := fun N (z : κ N) (u : I)=>{ω |
    ((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*|z.val.im|)<
      ‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z.val (internalEntryAddHom u.1 u.2)
        (W.entryTuple (N+1) ω)‖}
  have ht : ∀t : ℝ,0<t→∀ᶠ N : ℕ in atTop,∀z : κ N,∀u : I,
      μ (G N z u)≤ENNReal.ofReal ((N+1:ℝ)^(-t)) := by
    intro t ht
    have hh := Filter.eventually_all.mpr (fun u : I=>C.averaged_entry_source_tail hP
      u.1 u.2 hγ hγone hε ht)
    filter_upwards [hh] with N hN
    intro z u
    simpa only [G,Nat.cast_add,Nat.cast_one] using hN u z.val z.property.1 z.property.2.1 z.property.2.2
  have hall := polynomial_family_union_tail_uniform (fun _=>I) G 0 ((d+1:ℝ)^2)
    (by positivity) (Eventually.of_forall (fun N=>by
      simp only [I,Fintype.card_prod,Fintype.card_fin,pow_zero,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      nlinarith)) ht hs
  filter_upwards [hall] with N hN
  intro z hre hlow hu
  let v : κ N := ⟨z,hre,hlow,hu⟩
  apply (measure_mono ?_).trans (by simpa only [Nat.cast_add,Nat.cast_one] using hN v)
  intro ω hω
  by_contra hout
  have hz : z.im≠0 := abs_pos.mp ((Real.rpow_pos_of_pos
    (by positivity : (0:ℝ)<(N+1:ℕ)) _).trans_le hlow)
  have hentry (α β : Fin (d+1)) :
      ‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z (internalEntryAddHom α β)
        (W.entryTuple (N+1) ω)‖≤((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*|z.im|) := by
    apply le_of_not_gt
    intro hh
    exact hout (Set.mem_iUnion.mpr ⟨(α,β),hh⟩)
  exact (not_lt_of_ge (W.norm_mean_centeredSchurInverse_le P hP z hz ω _
    (by positivity) hentry)) hω

end FluctuationAnalyticControl
namespace WignerInput
variable (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Unconditional fluctuation averaging for the canonical minimal pencil at
a regular energy, from the original Wigner assumptions. -/
theorem minimal_averaged_source_tail
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E : ℝ)
    (hR : ConditionR (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E) :
    ∃δ : ℝ,0<δ ∧ ∀γ ε s : ℝ,0<γ→γ≤1→0<ε→0<s→
      ∀ᶠN : ℕ in atTop,∀z : ℂ,|z.re-E|≤δ→((N+1:ℕ):ℝ)^(γ-1)≤|z.im|→|z.im|≤1→
        μ {ω | ((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*|z.im|)<
          ‖blockVectorMean (fun i : Fin (N+1)=>W.centeredSchurInverse
            (polynomialMinimalPencil p hp b₀ hb hr hs B) z i ω)‖}≤
          ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
  obtain ⟨C⟩ := W.minimal_fluctuation_analytic_control p hp b₀ hNil hb hr ho hs B E hR
  refine ⟨C.width,C.width_pos,?_⟩
  intro γ ε s hγ hγone hε hs'
  exact C.averaged_matrix_source_tail
    (polynomialMinimalPencil_realizes p hp b₀ hNil hb hr ho hs B) hγ hγone hε hs'

end WignerInput

end PolynomialWigner
