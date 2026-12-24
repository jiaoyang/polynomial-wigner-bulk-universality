import PolynomialWigner.SpectralRectangleGrid

/-! Polynomial-size spectral meshes with a quantified polynomial covering radius. -/
noncomputable section
open Filter
namespace PolynomialWigner

def spectralMeshSize (N L g : ℕ) : ℕ := (N+1)^(L+g)

abbrev PolynomialSpectralGridIndex (N L g : ℕ) :=
  Fin (spectralMeshSize N L g+1) × Fin (spectralMeshSize N L g+1)

theorem spectralMeshSize_pos (N L g : ℕ) : 0<spectralMeshSize N L g :=
  pow_pos (Nat.succ_pos N) _

theorem polynomialSpectralGridIndex_card_le (N L g : ℕ) :
    Fintype.card (PolynomialSpectralGridIndex N L g)≤4*(N+1)^(2*(L+g)) := by
  have h : 1≤spectralMeshSize N L g := spectralMeshSize_pos N L g
  simp only [PolynomialSpectralGridIndex,Fintype.card_prod,Fintype.card_fin]
  have he : (N+1)^(2*(L+g))=(spectralMeshSize N L g)^2 := by
    rw [Nat.mul_comm 2, pow_mul]
    rfl
  rw [he]
  nlinarith

/-- The index count has the unshifted polynomial form used by uniform moment
union bounds, despite the convenient N+1 convention in the actual grid. -/
theorem eventually_polynomialSpectralGridIndex_card_le (L g : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (Fintype.card (PolynomialSpectralGridIndex N L g):ℝ)≤
        (4*2^(2*(L+g)):ℝ)*(N:ℝ)^(2*(L+g)) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hcard : (Fintype.card (PolynomialSpectralGridIndex N L g):ℝ)≤
      4*((N+1:ℕ):ℝ)^(2*(L+g)) := by exact_mod_cast polynomialSpectralGridIndex_card_le N L g
  have hbase : ((N+1:ℕ):ℝ)≤2*(N:ℝ) := by exact_mod_cast (show N+1≤2*N by omega)
  apply hcard.trans
  calc
    _≤4*(2*(N:ℝ))^(2*(L+g)) := by gcongr
    _=_ := by rw [mul_pow]; ring

theorem spectralMesh_radius_le {a b t H C : ℝ} (hwidth : b-a≤C)
    (ht : 0≤t) (hC : 0≤C) (N L g : ℕ)
    (hH : H≤((N+1:ℕ):ℝ)^g) :
    (b-a)/(spectralMeshSize N L g:ℝ)+(H-t)/(spectralMeshSize N L g:ℝ)≤
      (C+1)/((N+1:ℕ):ℝ)^L := by
  have hb : (1:ℝ)≤(N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hg : (1:ℝ)≤((N+1:ℕ):ℝ)^g := one_le_pow₀ hb
  have hpos : (0:ℝ)<(N+1:ℕ) := by positivity
  have hpow : (0:ℝ)<((N+1:ℕ):ℝ)^g := pow_pos hpos _
  have hden : (0:ℝ)<(spectralMeshSize N L g:ℝ) := by exact_mod_cast spectralMeshSize_pos N L g
  rw [←add_div]
  calc
    _≤((C+1)*((N+1:ℕ):ℝ)^g)/(spectralMeshSize N L g:ℝ) := by
      apply div_le_div_of_nonneg_right _ hden.le
      nlinarith [mul_le_mul_of_nonneg_left hg hC]
    _=_ := by
      simp only [spectralMeshSize,Nat.cast_pow,pow_add]
      field_simp
      ring

/-- The explicit grid has mesh O(N^-L) while its top may grow as N^g. -/
theorem polynomialSpectralGrid_cover {a b t H C : ℝ} (hwidth : b-a≤C)
    (ht : 0≤t) (hC : 0≤C) (N L g : ℕ)
    (hH : H≤((N+1:ℕ):ℝ)^g) {z : ℂ}
    (hz : z∈spectralRectangle a b t H) :
    ∃ j : PolynomialSpectralGridIndex N L g,
      ‖z-spectralGridPoint a b t H (spectralMeshSize N L g) (spectralMeshSize N L g) j‖≤
        (C+1)/((N+1:ℕ):ℝ)^L := by
  obtain ⟨j,hj⟩ := spectralGridPoint_cover (spectralMeshSize_pos N L g)
    (spectralMeshSize_pos N L g) hz
  exact ⟨j,hj.trans (spectralMesh_radius_le hwidth ht hC N L g hH)⟩

theorem polynomialSpectralGrid_cover_rpow {a b t H C : ℝ} (hwidth : b-a≤C)
    (ht : 0≤t) (hC : 0≤C) (N L g : ℕ)
    (hH : H≤((N+1:ℕ):ℝ)^g) {z : ℂ}
    (hz : z∈spectralRectangle a b t H) :
    ∃ j : PolynomialSpectralGridIndex N L g,
      ‖z-spectralGridPoint a b t H (spectralMeshSize N L g) (spectralMeshSize N L g) j‖≤
        (C+1)*((N+1:ℕ):ℝ)^(-(L:ℝ)) := by
  simpa only [Real.rpow_neg (by positivity : (0:ℝ)≤(N+1:ℕ)),Real.rpow_natCast,div_eq_mul_inv]
    using polynomialSpectralGrid_cover hwidth ht hC N L g hH hz

end PolynomialWigner
