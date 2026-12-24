import PolynomialWigner.WignerPolynomialNorm
import PolynomialWigner.CanonicalMomentEvent

/-! Polynomial dependence of the actual Schur row, pair, triple and source
constants on an input operator cutoff. This supplies the small N powers for a
variable-cutoff local-law event; it does not replace a fixed-cutoff event field. -/
noncomputable section
open scoped BigOperators Matrix.L2OpNorm
open MeasureTheory Filter
namespace PolynomialWigner

/-- A dimension-independent polynomial majorant on cutoffs R≥1. -/
def CutoffPolynomialBound (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∃ d : ℕ, ∀R : ℝ, 1≤R → |f R|≤C*R^d

namespace CutoffPolynomialBound

theorem const (c : ℝ) : CutoffPolynomialBound (fun _=>c) :=
  ⟨|c|,abs_nonneg _,0,fun _ _=>by simp⟩

theorem add {f g : ℝ → ℝ} (hf : CutoffPolynomialBound f) (hg : CutoffPolynomialBound g) :
    CutoffPolynomialBound (fun R=>f R+g R) := by
  obtain ⟨C,hC,d,hf⟩ := hf
  obtain ⟨D,hD,e,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,d+e,fun R hR=>?_⟩
  calc
    _≤|f R|+|g R| := abs_add _ _
    _≤C*R^d+D*R^e := add_le_add (hf R hR) (hg R hR)
    _≤C*R^(d+e)+D*R^(d+e) := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right _ _)) hC)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_left _ _)) hD)
    _=_ := by ring

theorem mul {f g : ℝ → ℝ} (hf : CutoffPolynomialBound f) (hg : CutoffPolynomialBound g) :
    CutoffPolynomialBound (fun R=>f R*g R) := by
  obtain ⟨C,hC,d,hf⟩ := hf
  obtain ⟨D,hD,e,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,d+e,fun R hR=>?_⟩
  rw [abs_mul]
  exact (mul_le_mul (hf R hR) (hg R hR) (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

theorem pow {f : ℝ → ℝ} (hf : CutoffPolynomialBound f) (n : ℕ) :
    CutoffPolynomialBound (fun R=>f R^n) := by
  obtain ⟨C,hC,d,hf⟩ := hf
  refine ⟨C^n,pow_nonneg hC _,d*n,fun R hR=>?_⟩
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hf R hR) n).trans_eq (by rw [mul_pow,pow_mul])

theorem sqrt {f : ℝ → ℝ} (hf : CutoffPolynomialBound f) :
    CutoffPolynomialBound (fun R=>Real.sqrt (f R)) := by
  obtain ⟨C,hC,d,hf⟩ := hf
  refine ⟨C+1,by linarith,d,fun R hR=>?_⟩
  have hp : 1≤R^d := one_le_pow₀ hR
  have hCp : 0≤C*R^d := mul_nonneg hC (zero_le_one.trans hp)
  have hs : Real.sqrt (f R)≤C*R^d+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    exact (le_abs_self _).trans ((hf R hR).trans (by nlinarith [sq_nonneg (C*R^d)]))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hs.trans (by nlinarith)

/-- A polynomial cutoff can be chosen small enough to spend any prescribed
power N^ρ; the cutoff exponent is fixed before N and the random state. -/
theorem rpow_loss {f : ℝ → ℝ} (hf : CutoffPolynomialBound f)
    {ρ : ℝ} (hρ : 0<ρ) :
    ∃δ : ℝ, 0<δ ∧ ∀ᶠ N : ℕ in atTop, |f ((N:ℝ)^δ)|≤(N:ℝ)^ρ := by
  obtain ⟨C,hC,d,hf⟩ := hf
  let δ : ℝ := ρ/(2*(d+1))
  have hδ : 0<δ := div_pos hρ (by positivity)
  have hd : δ*d≤ρ/2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0<2*((d:ℝ)+1) by positivity)).mpr
    nlinarith
  refine ⟨δ,hδ,?_⟩
  have hc : ∀ᶠ N : ℕ in atTop, C≤(N:ℝ)^(ρ/2) :=
    ((tendsto_rpow_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop C)
  filter_upwards [hc,eventually_ge_atTop 1] with N hCN hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hnpos : (0:ℝ)<N := zero_lt_one.trans_le hn1
  calc
    _≤C*((N:ℝ)^δ)^d := hf _ (Real.one_le_rpow hn1 hδ.le)
    _≤(N:ℝ)^(ρ/2)*((N:ℝ)^δ)^d :=
      mul_le_mul_of_nonneg_right hCN (by positivity)
    _=(N:ℝ)^(ρ/2+δ*d) := by rw [←Real.rpow_mul_natCast hnpos.le,←Real.rpow_add hnpos]
    _≤(N:ℝ)^ρ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

theorem abs {f : ℝ → ℝ} (hf : CutoffPolynomialBound f) :
    CutoffPolynomialBound (fun R=>|f R|) := by
  simpa only [CutoffPolynomialBound,abs_abs] using hf

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀i∈s,CutoffPolynomialBound (f i)) :
    CutoffPolynomialBound (fun R=>∑i∈s,f i R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

/-- All constants in a finite packet can use the same input cutoff exponent. -/
theorem finite_rpow_loss {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀i,CutoffPolynomialBound (f i)) {ρ : ℝ} (hρ : 0<ρ) :
    ∃δ : ℝ,0<δ ∧ ∀ᶠ N : ℕ in atTop,∀i,|f i ((N:ℝ)^δ)|≤(N:ℝ)^ρ := by
  obtain ⟨δ,hδ,hs⟩ := (sum Finset.univ (fun i R=>|f i R|) (fun i _=>(hf i).abs)).rpow_loss hρ
  refine ⟨δ,hδ,hs.mono (fun N hN i=>?_ )⟩
  rw [abs_of_nonneg (Finset.sum_nonneg (fun j _=>abs_nonneg _))] at hN
  exact (Finset.single_le_sum (fun j _=>abs_nonneg _) (Finset.mem_univ i)).trans hN

end CutoffPolynomialBound

theorem polynomialBlockL2Constant_cutoffPolynomialBound {k : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (P : Matrix ι κ (NCPolynomial k)) :
    CutoffPolynomialBound (polynomialBlockL2Constant P) :=
  ⟨polynomialBlockL2Constant P 1,polynomialBlockL2Constant_nonneg _ _,polynomialBlockDegree P,
    fun R hR=>by simpa only [abs_of_nonneg (polynomialBlockL2Constant_nonneg P R)] using
      polynomialBlockL2Constant_le_power P hR⟩

theorem schurRowConstant_cutoffPolynomialBound {a v : ℝ → ℝ}
    (ha : CutoffPolynomialBound a) (hv : CutoffPolynomialBound v) (M : ℝ) :
    CutoffPolynomialBound (fun R=>schurRowConstant (a R) (v R) M) :=
  ((CutoffPolynomialBound.const 2).mul (ha.pow 2)).add
    (((CutoffPolynomialBound.const 2).mul (hv.pow 2)).mul (CutoffPolynomialBound.const M))

theorem schurOperatorConstant_cutoffPolynomialBound {a v : ℝ → ℝ}
    (ha : CutoffPolynomialBound a) (hv : CutoffPolynomialBound v) :
    CutoffPolynomialBound (fun R=>schurOperatorConstant (a R) (v R)) :=
  (CutoffPolynomialBound.const 2).mul (ha.add (hv.pow 2))

theorem schurPairHSConstant_cutoffPolynomialBound {a v : ℝ → ℝ}
    (ha : CutoffPolynomialBound a) (hv : CutoffPolynomialBound v) (d : ℕ) (b M : ℝ) :
    CutoffPolynomialBound (fun R=>schurPairHSConstant d (a R) b (v R) M) := by
  unfold schurPairHSConstant
  exact ((ha.mul (CutoffPolynomialBound.const b)).mul
    (((CutoffPolynomialBound.const 2).mul
      (((CutoffPolynomialBound.const (d+1)).mul
        (schurRowConstant_cutoffPolynomialBound ha hv M)).sqrt)).add
      (((CutoffPolynomialBound.const (d+1)).mul (ha.pow 2)).sqrt))).add (hv.pow 2)

theorem canonicalSchurConstants_cutoffPolynomialBound {a v : ℝ → ℝ}
    (ha : CutoffPolynomialBound a) (hv : CutoffPolynomialBound v) (d : ℕ) (b M : ℝ) :
    CutoffPolynomialBound (fun R=>CanonicalMomentData.schurQ₂ (d:=d) (a R) (v R) b M) ∧
    CutoffPolynomialBound (fun R=>CanonicalMomentData.schurE₂ (d:=d) (a R) (v R) b M) ∧
    CutoffPolynomialBound (fun R=>CanonicalMomentData.schurQ₃ (d:=d) (a R) (v R) b M) ∧
    CutoffPolynomialBound (fun R=>CanonicalMomentData.schurE₃ (d:=d) (a R) (v R) b M) ∧
    CutoffPolynomialBound (fun R=>(d+1:ℝ)*Real.sqrt (schurRowConstant (a R) (v R) M)) ∧
    CutoffPolynomialBound (fun R=>Real.sqrt (CanonicalMomentData.schurE₂ (d:=d) (a R) (v R) b M)) ∧
    CutoffPolynomialBound (fun R=>2*Real.sqrt (CanonicalMomentData.schurE₃ (d:=d) (a R) (v R) b M)) := by
  have hrow := schurRowConstant_cutoffPolynomialBound ha hv M
  have hpair := schurPairHSConstant_cutoffPolynomialBound ha hv d b M
  have hop := schurOperatorConstant_cutoffPolynomialBound ha hv
  have hQ₂ := ((CutoffPolynomialBound.const (d+1)).mul hrow).mul (CutoffPolynomialBound.const b)
  have hE₂ := (CutoffPolynomialBound.const (d+1)).mul (hpair.pow 2)
  have hQ₃ := (hQ₂.mul (CutoffPolynomialBound.const b)).mul hop
  have hE₃ := (CutoffPolynomialBound.const (d+1)).mul
    (((hpair.mul (CutoffPolynomialBound.const b)).mul hop).pow 2)
  exact ⟨hQ₂,hE₂,hQ₃,hE₃,(CutoffPolynomialBound.const (d+1)).mul hrow.sqrt,
    hE₂.sqrt,(CutoffPolynomialBound.const 2).mul hE₃.sqrt⟩

end PolynomialWigner
