import PolynomialWigner_Paper.Disk
import PolynomialWigner.ActualReplacementEvent

/-! A.1. Localize the Taylor majorant directly on the entire contraction
rectangle. The averaged Taylor theorem treats the complement in L². -/
noncomputable section
open Matrix Filter MeasureTheory
open scoped Topology Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 1200000

theorem HighProbability.nat {G : ℕ → Set Ω} (h : HighProbability μ G) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, μ.real (G N)ᶜ ≤ ((N:ℝ)^q)⁻¹ := by
  filter_upwards [h.2 (q+1) (by positivity),eventually_ge_atTop 1] with N hn hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  apply he.trans
  rw [Real.rpow_neg (by positivity),Real.rpow_add (by positivity),Real.rpow_natCast,Real.rpow_one]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (le_mul_of_one_le_right (by positivity) h1)

variable [IsProbabilityMeasure μ]

theorem taylorEvent {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∃ G : ℕ → Set Ω, (∀ N, MeasurableSet (G N)) ∧
      (∀ q : ℕ, ∀ᶠ N : ℕ in atTop, μ.real (G N)ᶜ ≤ ((N:ℝ)^q)⁻¹) ∧
      ∀ N, ∀ ω ∈ G N, ∀ (a : EntryIndex k N), ∀ t ∈ entryUnitSquare,
      ∀ z : ℂ, |z.re-E| ≤ r → (N:ℝ)^(γ-1) ≤ |z.im| → |z.im| ≤ 1 →
        let T := (P.evaluate z (hermitianMatricesFromEntries (contractEntry a (W.entryTuple N ω) t)))⁻¹
        PriorBounds T |z.im| C ∧ PriorBounds Tᴴ |z.im| C := by
  obtain ⟨r,R,M,ha,_,hm,h⟩ := priorBounds S hp W E hr
  obtain ⟨ρ,D,C,hρ,_,hc,hc'⟩ := replacementDisk S hp (R:=R) hm
  refine ⟨r,C,ha,hc,?_⟩
  intro γ hg hg'
  obtain ⟨G,hG,hgood⟩ := h γ hg hg'
  refine ⟨fun N => G N ∩ W.entryDiskEvent N ρ,
    fun N => (hG.1 N).inter (W.measurableSet_entryDiskEvent N ρ),
    W.intersect_entryDiskEvent_overwhelming G ρ hρ hG.nat,?_⟩
  rintro N ω ⟨hω,hx⟩ a t ht z hz hl hu
  obtain ⟨hn,hr',hb⟩ := hgood N ω hω
  letI : NeZero N := ⟨hn.ne'⟩
  let x := W.entryTuple N ω
  let y := fun j : OtherEntry a => x j
  let w : ℂ := ⟨t.1*(x a).re,t.2*(x a).im⟩
  have hrep : replaceEntry a (x a) y = x := replaceEntry_original (fun j (_ : Unit) => x j) a ()
  have he : frozen a y (x a) = fun r => W.X N r ω := by
    rw [frozen,hrep]; exact W.hermitianMatricesFromEntries_entryTuple _ _
  have hw : contractEntry a (W.entryTuple N ω) t = replaceEntry a w y := by
    funext j
    by_cases hj : j=a
    · subst j; simp [contractEntry,w,x]
    · simp [contractEntry,replaceEntry,hj,y,x]
  have hx' : ‖x a‖ ≤ ρ := hx a
  have hw' : ‖w‖ ≤ 2*ρ := (complex_contract_norm_le (x a) t ht).trans (by linarith)
  have hne := abs_pos.mp ((Real.rpow_pos_of_pos (by positivity : 0 < (N:ℝ)) _).trans_le hl)
  have hd := hc' N a y z (x a) w ρ hρ.le le_rfl hne hu hx' hw' (by rw [he]; exact hr')
    (by rw [he]; exact (hb z hz hl hu).1.block)
  rw [hw]
  exact hd.2.2

#print axioms taylorEvent
end PolynomialWigner.Paper45
