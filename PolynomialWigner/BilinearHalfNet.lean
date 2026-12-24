import PolynomialWigner.FiniteDimensionalHalfNet
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-! Two half-nets control a genuine continuous bilinear map. -/
noncomputable section
namespace PolynomialWigner
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem linear_norm_le_twice_half_net (T : E→L[ℝ] F) (s : Finset E)
    (hs : ∀x:E,‖x‖≤1→∃y∈s,‖x-y‖≤(1/2:ℝ))
    (C : ℝ) (hC : 0≤C) (hT : ∀y∈s,‖T y‖≤C) : ‖T‖≤2*C := by
  have hh : ‖T‖≤C+‖T‖/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hs x hx.le
    calc
      ‖T x‖ ≤ ‖T y‖+‖T (x-y)‖ := by
        rw [map_sub]
        simpa only [norm_sub_rev] using norm_le_insert (T y) (T x)
      _ ≤ C+‖T‖*‖x-y‖ := add_le_add (hT y hy) (T.le_opNorm _)
      _ ≤ C+‖T‖/2 := by nlinarith [mul_le_mul_of_nonneg_left hxy (norm_nonneg T)]
  linarith

theorem bilinear_norm_le_four_half_net (B : E→L[ℝ] F→L[ℝ] G)
    (s : Finset E) (t : Finset F)
    (hs : ∀x:E,‖x‖≤1→∃y∈s,‖x-y‖≤(1/2:ℝ))
    (ht : ∀x:F,‖x‖≤1→∃y∈t,‖x-y‖≤(1/2:ℝ))
    (C : ℝ) (hC : 0≤C) (hB : ∀x∈s,∀y∈t,‖B x y‖≤C) : ‖B‖≤4*C := by
  have h := linear_norm_le_twice_half_net B s hs (2*C) (by positivity)
    (fun x hx=>linear_norm_le_twice_half_net (B x) t ht C hC (hB x hx))
  nlinarith


open scoped BigOperators

theorem bilinear_norm_pow_le_half_net_sum (B : E→L[ℝ] F→L[ℝ] G)
    (s : Finset E) (t : Finset F)
    (hs : ∀x:E,‖x‖≤1→∃y∈s,‖x-y‖≤(1/2:ℝ))
    (ht : ∀x:F,‖x‖≤1→∃y∈t,‖x-y‖≤(1/2:ℝ)) (q : ℕ) :
    ‖B‖^q≤4^q*(∑x∈s,∑y∈t,‖B x y‖^q) := by
  classical
  have hsn : s.Nonempty := by obtain ⟨x,hx,_⟩ := hs 0 (by simp); exact ⟨x,hx⟩
  have htn : t.Nonempty := by obtain ⟨x,hx,_⟩ := ht 0 (by simp); exact ⟨x,hx⟩
  obtain ⟨p,hp,hmax⟩ := (s.product t).exists_max_image (fun p=>‖B p.1 p.2‖) (hsn.product htn)
  have hb := bilinear_norm_le_four_half_net B s t hs ht ‖B p.1 p.2‖ (norm_nonneg _)
    (fun x hx y hy=>hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩))
  have hsum : ‖B p.1 p.2‖^q≤∑x∈s,∑y∈t,‖B x y‖^q := by
    have hp' := Finset.mem_product.mp hp
    exact (Finset.single_le_sum (f:=fun y=>‖B p.1 y‖^q)
      (fun y _=>pow_nonneg (norm_nonneg _) q) hp'.2).trans
      (Finset.single_le_sum (f:=fun x=>∑y∈t,‖B x y‖^q)
        (fun x _=>Finset.sum_nonneg (fun y _=>pow_nonneg (norm_nonneg _) q)) hp'.1)
  calc
    _ ≤ (4*‖B p.1 p.2‖)^q := pow_le_pow_left₀ (norm_nonneg B) hb q
    _ = 4^q*‖B p.1 p.2‖^q := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end PolynomialWigner
