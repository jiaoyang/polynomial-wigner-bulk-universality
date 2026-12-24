import PolynomialWigner.StochasticLogScale
import PolynomialWigner.MesoscopicCounting

/-! The absolute reciprocal sum in the microscopic comparison follows
from the original local count event and a polynomial spectral diameter. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

def microscopicDyadicDepth (B N : ℕ) : ℕ := (B+2)*(Nat.clog 2 N+1)

theorem microscopicDyadicDepth_stochastic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (B : ℕ) :
    StochasticallyDominated μ (fun N _ => (microscopicDyadicDepth B N:ℝ)) (fun _ => 1) := by
  have h := ((stochasticallyDominated_clog_nat (μ:=μ)).add_one_scale
    (stochasticallyDominated_const (μ:=μ) 1)).const_mul ((B:ℝ)+2)
  simpa only [microscopicDyadicDepth,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using h

/-- This logarithmic dyadic depth covers every polynomial spectral diameter
at any height at least a fixed constant times N⁻¹. -/
theorem microscopicDyadicDepth_covers (B : ℕ) (c : ℝ) (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, c/(N:ℝ)≤t → (N:ℝ)^B<(2:ℝ)^(microscopicDyadicDepth B N)*t := by
  filter_upwards [eventually_constant_le_nat_rpow (2/c) 1 (by norm_num),eventually_ge_atTop 1]
    with N hNc hN t ht
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hcN : 1<c*(N:ℝ) := by
    rw [Real.rpow_one] at hNc
    have hh := (div_le_iff₀ hc).mp hNc
    nlinarith
  have hb : N≤2^(Nat.clog 2 N+1) :=
    (Nat.le_pow_clog (by norm_num) N).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have hp : (N:ℝ)^(B+2)≤(2:ℝ)^(microscopicDyadicDepth B N) := by
    have hh := Nat.pow_le_pow_left hb (B+2)
    rw [← pow_mul] at hh
    have hh' : N^(B+2)≤2^(microscopicDyadicDepth B N) := by
      simpa only [microscopicDyadicDepth,mul_comm] using hh
    exact_mod_cast hh' 
  calc
    (N:ℝ)^B < (N:ℝ)^B*(c*(N:ℝ)) := lt_mul_of_one_lt_right (pow_pos hn _) hcN
    _ = (N:ℝ)^(B+2)*(c/(N:ℝ)) := by rw [pow_add]; field_simp; ring
    _ ≤ (2:ℝ)^(microscopicDyadicDepth B N)*t :=
      mul_le_mul hp ht (div_nonneg hc.le hn.le) (by positivity)

def normalizedReciprocalSum {N : ℕ} (x : Fin N → ℝ) (z : ℂ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i, ‖((x i:ℂ)-z)⁻¹‖

/-- Equation (3.7), in the form needed by Proposition 4.2, from the original
count event. The dyadic count cost is proved logarithmic and absorbed. -/
theorem normalizedReciprocalSum_stochasticallyDominated_of_counts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E : ℝ) (z : ℕ → ℂ) (t : ℕ → ℝ)
    (B : ℕ) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (Count : ℕ → Ω → ℝ) (hCount : StochasticallyDominated μ Count (fun _ => 1))
    (G : ℕ → Set Ω)
    (hG : ∀ D : ℝ, 0<D → ∀ᶠ N in atTop, μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hgeometry : ∀ᶠ N : ℕ in atTop, c/(N:ℝ)≤t N ∧ (z N).im≠0 ∧
      ‖z N-(E:ℂ)‖≤t N/2 ∧ t N/|(z N).im|≤C)
    (hdiam : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ i, |x N ω i-E|≤(N:ℝ)^B)
    (hcount : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ v, c/(N:ℝ)≤v →
      particleCount (x N ω) (E-v) (E+v)≤(N:ℝ)*|Count N ω| * v) :
    StochasticallyDominated μ (fun N ω => normalizedReciprocalSum (x N ω) (z N)) (fun _ => 1) := by
  have hdepth := (microscopicDyadicDepth_stochastic (μ:=μ) B).const_mul 4
  have hbudget := hCount.abs.mul ((stochasticallyDominated_const (μ:=μ) C).add_one_scale hdepth)
  simp only [mul_one] at hbudget
  apply hbudget.mono_on_good_event G hG _ (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hgeometry,hdiam,hcount,microscopicDyadicDepth_covers B c hc,eventually_ge_atTop 1]
    with N hgeo hdiamN hcountN hdepthN hN
  intro ω hω
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ht : 0<t N := (div_pos hc hn).trans_le hgeo.1
  have hh := sum_norm_reciprocal_le_of_count_bound (J:=microscopicDyadicDepth B N)
    (x N ω) E (t N) ((N:ℝ)*|Count N ω|) (z N) ht (by positivity) hgeo.2.1 hgeo.2.2.1
    (fun i => (hdiamN ω hω i).trans_lt (hdepthN _ hgeo.1))
    (fun v hv => hcountN ω hω v (hgeo.1.trans hv))
  have hbound : normalizedReciprocalSum (x N ω) (z N) ≤
      |Count N ω| * (C+4*(microscopicDyadicDepth B N:ℝ)) := by
    unfold normalizedReciprocalSum
    apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le)).trans
    calc
      _ ≤ (N:ℝ)⁻¹*((N:ℝ)*|Count N ω| * C+4*((N:ℝ)*|Count N ω|)*(microscopicDyadicDepth B N:ℝ)) := by
        gcongr
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hgeo.2.2.2 (by positivity)
      _ = _ := by field_simp [ne_of_gt hn]; ring
  rw [abs_of_nonneg (show 0≤normalizedReciprocalSum (x N ω) (z N) by
    unfold normalizedReciprocalSum; positivity)]
  exact hbound.trans (le_abs_self _)

end PolynomialWigner
