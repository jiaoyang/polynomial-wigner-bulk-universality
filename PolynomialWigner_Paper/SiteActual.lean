import PolynomialWigner_Paper.SiteJet
import PolynomialWigner_Paper.SiteMain

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M : ℝ} {L : PairMatrix d N}
    (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1200000

def realDirections (a : Fin k) (j : Upper N) : PairMatrix d N := P.actualHermitianDirections (a,j)
def siteCost (C M : ℝ) (r : ℕ) := 2^r * (1+baseCost P C M r)
def productCost (C M : ℝ) (r m n : ℕ) :=
  let b := siteCost P C M r
  2^r*(2^r*(2*b*(2^r*b)^m)*(2^r*b)^n)

theorem siteRealP (hL : Valid L) (h : ∀ s, Point (invs L s) η C)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M)
    (r : ℕ) (a : Fin k) (s : Bool) :
    SiteJet L (realDirections P a) η r 1 (2*siteCost P C M r * rho N η)
      (fun j => entryTest A B (physicalEntryDirection P.K (a,j) s)) := by
  refine ⟨fun _ => realP _ _ _,?_⟩
  intro l hl
  let f := fun (u : List Bool) (j : Upper N) => along (orderedPair (P.K a) j.1.1 j.1.2)
    (entryTest A B (physicalEntryDirection P.K (a,j) s)) u L
  have hd (j : Upper N) := alongComponents (combinesActual P (a,j))
    (smoothP A B (physicalEntryDirection P.K (a,j) s)) l L hL
  simp only [realDirections,hd]
  have ht (u : List Bool) (hu : u.length=l.length) :
      SiteBound η l.length 1 (baseCost P C M r*rho N η + baseCost P C M r*rho N η) (f u) := by
    have hm := siteP P A B hL h ha hb r a
    rw [← hu]
    have heq : f u = fun j : Upper N =>
        coeff (a,j) s false * along (orderedPair (P.K a) j.1.1 j.1.2)
          (entryTest A B (delta (P.K a) j.1.1 j.1.2 false)) u L +
        coeff (a,j) s true * along (orderedPair (P.K a) j.1.1 j.1.2)
          (entryTest A B (delta (P.K a) j.1.1 j.1.2 true)) u L :=
      funext fun j => entryComponents P A B L hL (a,j) s u
    rw [heq]
    exact ((hm false u (hu.le.trans hl)).phase (fun _ => coeffNorm _ _ _)).add
      ((hm true u (hu.le.trans hl)).phase (fun _ => coeffNorm _ _ _))
  apply (siteBlend a l f ht).mono
  have hc := (abs_nonneg _).trans (costMajor (C:=C) (M:=M) P r).1
  have he := (h false).pos
  have hr : 0 ≤ rho N η := by unfold rho; positivity
  unfold siteCost
  rw [← two_mul, mul_left_comm _ (2:ℝ),← mul_assoc _ _ (rho N η),← mul_assoc]
  gcongr
  · norm_num
  · linarith

theorem siteRealY (hL : Valid L) (h : ∀ s, Point (invs L s) η C) (hN : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (r : ℕ) (a : Fin k) :
    SiteJet L (realDirections P a) η r 0 (siteCost P C M r *
      max ‖fluctuation P z A B L‖ (psi N η)) (fun _ => fluctuation P z A B) := by
  refine ⟨fun _ => realY _ _ _ _,?_⟩
  intro l hl
  have hc := (abs_nonneg _).trans (costMajor (C:=C) (M:=M) P r).1
  have he := (h false).pos
  have hr : 0 ≤ psi N η := by unfold psi; positivity
  by_cases hh : l = []
  · subst l
    refine ⟨by unfold siteCost; positivity,fun _ => ?_,by simp⟩
    apply le_trans (le_max_left _ (psi N η))
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith))
  let f := fun (u : List Bool) (j : Upper N) => along (orderedPair (P.K a) j.1.1 j.1.2)
    (fluctuation P z A B) u L
  have hd (j : Upper N) := alongComponents (combinesActual P (a,j)) (smoothY P z A B) l L hL
  simp only [realDirections,hd]
  have ht (u : List Bool) (hu : u.length=l.length) :
      SiteBound η l.length 0 (baseCost P C M r * psi N η) (f u) := by
    rw [← hu]
    exact siteY P z A B hL h hN ha hb hz r a u (hu.le.trans hl)
      ((List.length_pos_of_ne_nil hh).trans_eq hu.symm)
  apply (siteBlend a l f ht).mono
  unfold siteCost
  rw [← mul_assoc]
  gcongr
  · norm_num
  · linarith
  · exact le_max_right _ _

theorem siteProduct (hL : Valid L) (h : ∀ s, Point (invs L s) η C) (hN : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (r m n : ℕ) (a : Fin k) (s : Bool) :
    SiteJet L (realDirections P a) η r 1
      (productCost P C M r m n * rho N η * max ‖fluctuation P z A B L‖ (psi N η) ^ (m+n))
      (fun j => productTest P z A B (physicalEntryDirection P.K (a,j) s) m n) := by
  have hp := siteRealP P A B hL h ha hb r a s
  have hy := siteRealY P z A B hL h hN ha hb hz r a
  have ht := (hp.mul (hy.pow hL m) hL).mul (hy.star.pow hL n) hL
  unfold productCost
  convert ht using 1
  simp only [mul_pow,pow_add]
  ring

#print axioms siteProduct
end PolynomialWigner.Paper45
