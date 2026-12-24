import PolynomialWigner.SpectralRectangleGrid

/-! The descending grid can always approximate from above in imaginary part.
This preserves the point-dependent square-root resolvent scale. -/
noncomputable section
namespace PolynomialWigner

 theorem affineMesh_cover_below {a b x : ℝ} {n : ℕ} (hn : 0<n) (hx : x∈Set.Icc a b) :
    ∃j : Fin (n+1),affineMesh a b n j≤x ∧ |x-affineMesh a b n j|≤(b-a)/(n:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab|hab
  · have hxa : x=a := by linarith [hx.1,hx.2]
    refine ⟨0,?_,?_⟩ <;> simp [hxa,←hab]
  have hw : 0<b-a := sub_pos.mpr hab
  let u := (x-a)*(n:ℝ)/(b-a)
  have hu : 0≤u := div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hn'.le) hw.le
  have hun : u≤n := (div_le_iff₀ hw).mpr (by nlinarith [hx.2])
  let j : Fin (n+1) := ⟨Nat.floor u,Nat.lt_succ_of_le (Nat.floor_le_of_le hun)⟩
  have hf : (j:ℝ)*(b-a)≤(x-a)*(n:ℝ) := (le_div_iff₀ hw).mp (Nat.floor_le hu)
  have hg : (x-a)*(n:ℝ)<((j:ℝ)+1)*(b-a) := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one u)
  have hc : ((b-a)*(j:ℝ)/(n:ℝ))*(n:ℝ)=(b-a)*(j:ℝ) := div_mul_cancel₀ _ hn'.ne'
  have hd : ((b-a)/(n:ℝ))*(n:ℝ)=b-a := div_mul_cancel₀ _ hn'.ne'
  have hnonneg : 0≤x-affineMesh a b n j := by dsimp [affineMesh]; nlinarith
  refine ⟨j,by linarith,?_⟩
  rw [abs_of_nonneg hnonneg]
  dsimp [affineMesh]
  nlinarith

 theorem descendingMesh_cover_above {t H y : ℝ} {n : ℕ} (hn : 0<n) (hy : y∈Set.Icc t H) :
    ∃j : Fin (n+1),y≤descendingMesh t H n j ∧ |y-descendingMesh t H n j|≤(H-t)/(n:ℝ) := by
  obtain ⟨j,hbelow,hj⟩ := affineMesh_cover_below hn
    (show H+t-y∈Set.Icc t H by constructor <;> linarith [hy.1,hy.2])
  refine ⟨j,?_,?_⟩
  · rw [descendingMesh_eq]; linarith
  · rw [descendingMesh_eq]
    have he : y-(H+t-affineMesh t H n j)=-(H+t-y-affineMesh t H n j) := by ring
    rw [he,abs_neg]
    exact hj

 theorem spectralGridPoint_cover_above {a b t H : ℝ} {m n : ℕ} (hm : 0<m) (hn : 0<n)
    {z : ℂ} (hz : z∈spectralRectangle a b t H) :
    ∃j : Fin (m+1) × Fin (n+1),z.im≤(spectralGridPoint a b t H m n j).im ∧
      ‖z-spectralGridPoint a b t H m n j‖≤(b-a)/(m:ℝ)+(H-t)/(n:ℝ) := by
  obtain ⟨i,hi⟩ := affineMesh_cover hm hz.1
  obtain ⟨j,habove,hj⟩ := descendingMesh_cover_above hn hz.2
  refine ⟨(i,j),by simpa only [spectralGridPoint_im] using habove,?_⟩
  calc
    _≤|(z-spectralGridPoint a b t H m n (i,j)).re|+
       |(z-spectralGridPoint a b t H m n (i,j)).im| := Complex.norm_le_abs_re_add_abs_im _
    _≤_ := by simpa only [Complex.sub_re,Complex.sub_im,spectralGridPoint_re,spectralGridPoint_im] using add_le_add hi hj

end PolynomialWigner
