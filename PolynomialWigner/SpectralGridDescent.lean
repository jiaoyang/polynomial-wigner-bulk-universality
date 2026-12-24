import PolynomialWigner.PolynomialSpectralGrid
import PolynomialWigner.FiniteBranchDescent

/-! A descending finite spectral mesh combines continuity with collective
branch improvement; the final covering step reaches the full rectangle. -/
namespace PolynomialWigner

theorem spectralGrid_branch_descent {ι : Type*} (F : ℂ → ι → ℝ)
    {a b t H : ℝ} (hab : a≤b) (htH : t≤H) {m n : ℕ}
    (hm : 0<m) (hn : 0<n) (r B K : ℝ)
    (hinit : ∀ i : Fin (m+1),∀ c,
      F (Complex.ofReal (affineMesh a b m i)+Complex.ofReal H*Complex.I) c≤r)
    (hstep : ∀ z∈spectralRectangle a b t H,∀ w∈spectralRectangle a b t H,∀ c,
      F z c≤F w c+K*‖z-w‖)
    (himprove : ∀ j : Fin (m+1) × Fin (n+1),
      (∀ c,F (spectralGridPoint a b t H m n j) c≤r)→
      ∀ c,F (spectralGridPoint a b t H m n j) c≤B)
    (hgap : B+K*((H-t)/(n:ℝ))≤r) :
    ∀ j : Fin (m+1) × Fin (n+1),∀ c,F (spectralGridPoint a b t H m n j) c≤B := by
  rintro ⟨i,j⟩ c
  apply finite_family_branch_descent
    (fun j c=>F (spectralGridPoint a b t H m n (i,j)) c) r B (K*((H-t)/(n:ℝ)))
    (by simpa only [spectralGridPoint_top] using hinit i) ?_ (fun j=>himprove (i,j)) hgap j c
  intro j c
  have hh := hstep _ (spectralGridPoint_mem hab htH hm hn (i,j.succ))
    _ (spectralGridPoint_mem hab htH hm hn (i,j.castSucc)) c
  rw [norm_sub_rev,spectralGridPoint_step_norm a b htH m n i j] at hh
  exact hh

/-- The resulting estimate extends to every spectral parameter in the
rectangle. Only mesh points require the improvement hypothesis. -/
theorem spectralRectangle_branch_descent {ι : Type*} (F : ℂ → ι → ℝ)
    {a b t H : ℝ} (hab : a≤b) (htH : t≤H) {m n : ℕ}
    (hm : 0<m) (hn : 0<n) (r B K : ℝ) (hK : 0≤K)
    (hinit : ∀ i : Fin (m+1),∀ c,
      F (Complex.ofReal (affineMesh a b m i)+Complex.ofReal H*Complex.I) c≤r)
    (hstep : ∀ z∈spectralRectangle a b t H,∀ w∈spectralRectangle a b t H,∀ c,
      F z c≤F w c+K*‖z-w‖)
    (himprove : ∀ j : Fin (m+1) × Fin (n+1),
      (∀ c,F (spectralGridPoint a b t H m n j) c≤r)→
      ∀ c,F (spectralGridPoint a b t H m n j) c≤B)
    (hgap : B+K*((H-t)/(n:ℝ))≤r) :
    ∀ z∈spectralRectangle a b t H,∀ c,F z c≤B+K*((b-a)/(m:ℝ)+(H-t)/(n:ℝ)) := by
  intro z hz c
  obtain ⟨j,hj⟩ := spectralGridPoint_cover hm hn hz
  have hg := spectralGrid_branch_descent F hab htH hm hn r B K hinit hstep himprove hgap j c
  exact (hstep z hz _ (spectralGridPoint_mem hab htH hm hn j) c).trans
    (add_le_add hg (mul_le_mul_of_nonneg_left hj hK))

end PolynomialWigner
