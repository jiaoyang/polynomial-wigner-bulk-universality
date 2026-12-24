import PolynomialWigner.HighImaginaryPath
import Mathlib.Algebra.Order.Floor.Semiring

/-! Explicit finite rectangular spectral grids, with descending height order. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

def affineMesh (a b : ℝ) (n : ℕ) (j : Fin (n+1)) : ℝ :=
  a+(b-a)*(j:ℝ)/(n:ℝ)

theorem affineMesh_mem {a b : ℝ} (hab : a≤b) {n : ℕ} (hn : 0<n)
    (j : Fin (n+1)) : affineMesh a b n j ∈ Set.Icc a b := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hj : (j:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have h0 : 0≤(b-a)*(j:ℝ)/(n:ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) hn'.le
  have h1 : (b-a)*(j:ℝ)/(n:ℝ)≤b-a :=
    (div_le_iff₀ hn').mpr (by nlinarith)
  constructor <;> dsimp [affineMesh] <;> linarith

@[simp] theorem affineMesh_zero (a b : ℝ) (n : ℕ) : affineMesh a b n 0=a := by
  simp [affineMesh]

@[simp] theorem affineMesh_last (a b : ℝ) {n : ℕ} (hn : 0<n) :
    affineMesh a b n (Fin.last n)=b := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp [affineMesh,hn']

theorem affineMesh_step (a b : ℝ) {n : ℕ} (j : Fin n) :
    affineMesh a b n j.succ-affineMesh a b n j.castSucc=(b-a)/(n:ℝ) := by
  simp only [affineMesh,Fin.val_succ,Fin.coe_castSucc,Nat.cast_add,Nat.cast_one]
  ring

/-- Every point of an interval is within one mesh length of a mesh point. -/
theorem affineMesh_cover {a b x : ℝ} {n : ℕ} (hn : 0<n) (hx : x∈Set.Icc a b) :
    ∃ j : Fin (n+1), |x-affineMesh a b n j|≤(b-a)/(n:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab|hab
  · have hxa : x=a := by linarith [hx.1,hx.2]
    refine ⟨0,?_⟩
    simp [hxa,←hab]
  have hw : 0<b-a := sub_pos.mpr hab
  let u := (x-a)*(n:ℝ)/(b-a)
  have hu : 0≤u := div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hn'.le) hw.le
  have hun : u≤n := (div_le_iff₀ hw).mpr (by nlinarith [hx.2])
  let j : Fin (n+1) := ⟨Nat.floor u,Nat.lt_succ_of_le (Nat.floor_le_of_le hun)⟩
  have hf : (j:ℝ)*(b-a)≤(x-a)*(n:ℝ) :=
    (le_div_iff₀ hw).mp (Nat.floor_le hu)
  have hg : (x-a)*(n:ℝ)<((j:ℝ)+1)*(b-a) :=
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one u)
  have hc : ((b-a)*(j:ℝ)/(n:ℝ))*(n:ℝ)=(b-a)*(j:ℝ) :=
    div_mul_cancel₀ _ hn'.ne'
  have hd : ((b-a)/(n:ℝ))*(n:ℝ)=b-a := div_mul_cancel₀ _ hn'.ne'
  have hnonneg : 0≤x-affineMesh a b n j := by
    dsimp [affineMesh]
    nlinarith
  refine ⟨j,?_⟩
  rw [abs_of_nonneg hnonneg]
  dsimp [affineMesh]
  nlinarith

def descendingMesh (t H : ℝ) (n : ℕ) (j : Fin (n+1)) : ℝ :=
  H-(H-t)*(j:ℝ)/(n:ℝ)

theorem descendingMesh_eq (t H : ℝ) (n : ℕ) (j : Fin (n+1)) :
    descendingMesh t H n j=H+t-affineMesh t H n j := by
  simp [descendingMesh,affineMesh]
  ring

theorem descendingMesh_mem {t H : ℝ} (htH : t≤H) {n : ℕ} (hn : 0<n)
    (j : Fin (n+1)) : descendingMesh t H n j∈Set.Icc t H := by
  rw [descendingMesh_eq]
  have h := affineMesh_mem htH hn j
  constructor <;> linarith [h.1,h.2]

@[simp] theorem descendingMesh_zero (t H : ℝ) (n : ℕ) :
    descendingMesh t H n 0=H := by simp [descendingMesh]

@[simp] theorem descendingMesh_last (t H : ℝ) {n : ℕ} (hn : 0<n) :
    descendingMesh t H n (Fin.last n)=t := by
  rw [descendingMesh_eq,affineMesh_last _ _ hn]
  ring

theorem descendingMesh_step (t H : ℝ) {n : ℕ} (j : Fin n) :
    descendingMesh t H n j.castSucc-descendingMesh t H n j.succ=(H-t)/(n:ℝ) := by
  simp only [descendingMesh,Fin.val_succ,Fin.coe_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem descendingMesh_cover {t H y : ℝ} {n : ℕ} (hn : 0<n) (hy : y∈Set.Icc t H) :
    ∃ j : Fin (n+1), |y-descendingMesh t H n j|≤(H-t)/(n:ℝ) := by
  obtain ⟨j,hj⟩ := affineMesh_cover hn (show H+t-y∈Set.Icc t H by constructor <;> linarith [hy.1,hy.2])
  refine ⟨j,?_⟩
  rw [descendingMesh_eq]
  have he : y-(H+t-affineMesh t H n j)=-(H+t-y-affineMesh t H n j) := by ring
  rw [he,abs_neg]
  exact hj

def spectralRectangle (a b t H : ℝ) : Set ℂ :=
  {z | z.re∈Set.Icc a b ∧ z.im∈Set.Icc t H}

def spectralGridPoint (a b t H : ℝ) (m n : ℕ)
    (j : Fin (m+1) × Fin (n+1)) : ℂ :=
  Complex.ofReal (affineMesh a b m j.1)+Complex.ofReal (descendingMesh t H n j.2)*Complex.I

@[simp] theorem spectralGridPoint_re (a b t H : ℝ) (m n : ℕ)
    (j : Fin (m+1) × Fin (n+1)) :
    (spectralGridPoint a b t H m n j).re=affineMesh a b m j.1 := by simp [spectralGridPoint]

@[simp] theorem spectralGridPoint_im (a b t H : ℝ) (m n : ℕ)
    (j : Fin (m+1) × Fin (n+1)) :
    (spectralGridPoint a b t H m n j).im=descendingMesh t H n j.2 := by simp [spectralGridPoint]

theorem spectralGridPoint_mem {a b t H : ℝ} (hab : a≤b) (htH : t≤H)
    {m n : ℕ} (hm : 0<m) (hn : 0<n) (j : Fin (m+1) × Fin (n+1)) :
    spectralGridPoint a b t H m n j∈spectralRectangle a b t H := by
  exact ⟨by simpa using affineMesh_mem hab hm j.1,by simpa using descendingMesh_mem htH hn j.2⟩

/-- The rectangular grid covers the entire rectangle in the complex norm. -/
theorem spectralGridPoint_cover {a b t H : ℝ} {m n : ℕ} (hm : 0<m) (hn : 0<n)
    {z : ℂ} (hz : z∈spectralRectangle a b t H) :
    ∃ j : Fin (m+1) × Fin (n+1),
      ‖z-spectralGridPoint a b t H m n j‖≤(b-a)/(m:ℝ)+(H-t)/(n:ℝ) := by
  obtain ⟨i,hi⟩ := affineMesh_cover hm hz.1
  obtain ⟨j,hj⟩ := descendingMesh_cover hn hz.2
  refine ⟨(i,j),?_⟩
  calc
    _≤|(z-spectralGridPoint a b t H m n (i,j)).re|+
       |(z-spectralGridPoint a b t H m n (i,j)).im| := Complex.norm_le_abs_re_add_abs_im _
    _≤_ := by simpa only [Complex.sub_re,Complex.sub_im,spectralGridPoint_re,spectralGridPoint_im] using add_le_add hi hj

def spectralRectangleGrid (a b t H : ℝ) (m n : ℕ) : Finset ℂ :=
  Finset.univ.image (spectralGridPoint a b t H m n)

theorem spectralRectangleGrid_card_le (a b t H : ℝ) (m n : ℕ) :
    (spectralRectangleGrid a b t H m n).card≤(m+1)*(n+1) := by
  exact (Finset.card_image_le).trans_eq (by simp)

theorem spectralRectangleGrid_mem {a b t H : ℝ} (hab : a≤b) (htH : t≤H)
    {m n : ℕ} (hm : 0<m) (hn : 0<n) {z : ℂ}
    (hz : z∈spectralRectangleGrid a b t H m n) :
    z∈spectralRectangle a b t H := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  exact spectralGridPoint_mem hab htH hm hn j

theorem spectralRectangleGrid_cover {a b t H : ℝ} {m n : ℕ} (hm : 0<m) (hn : 0<n)
    {z : ℂ} (hz : z∈spectralRectangle a b t H) :
    ∃ w∈spectralRectangleGrid a b t H m n,
      ‖z-w‖≤(b-a)/(m:ℝ)+(H-t)/(n:ℝ) := by
  obtain ⟨j,hj⟩ := spectralGridPoint_cover hm hn hz
  exact ⟨spectralGridPoint a b t H m n j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hj⟩

@[simp] theorem spectralGridPoint_top (a b t H : ℝ) (m n : ℕ) (i : Fin (m+1)) :
    spectralGridPoint a b t H m n (i,0)=
      Complex.ofReal (affineMesh a b m i)+Complex.ofReal H*Complex.I := by
  simp [spectralGridPoint]

theorem spectralGridPoint_step_norm (a b : ℝ) {t H : ℝ} (htH : t≤H)
    (m n : ℕ) (i : Fin (m+1)) (j : Fin n) :
    ‖spectralGridPoint a b t H m n (i,j.castSucc)-
      spectralGridPoint a b t H m n (i,j.succ)‖=(H-t)/(n:ℝ) := by
  have he : spectralGridPoint a b t H m n (i,j.castSucc)-
      spectralGridPoint a b t H m n (i,j.succ)=
      Complex.ofReal ((H-t)/(n:ℝ))*Complex.I := by
    apply Complex.ext
    · simp
    · simpa only [Complex.sub_im,spectralGridPoint_im,Complex.mul_im,
        Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,
        mul_zero,add_zero] using descendingMesh_step t H j
  rw [he,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr htH) (Nat.cast_nonneg n))]

end PolynomialWigner
