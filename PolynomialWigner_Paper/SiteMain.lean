import PolynomialWigner_Paper.SiteBound
import PolynomialWigner_Paper.Price

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M w u : ℝ} {L : PairMatrix d N}
    (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1050000

def psi (N : ℕ) (η : ℝ) := 1/((N:ℝ)*η^2)
def rho (N : ℕ) (η : ℝ) := 1/((N:ℝ)*η)

theorem Main.gainDiv {K : InternalMatrix d} {n b : ℕ} {f : Fin N → Fin N → ℂ}
    (h : Main η C K n b (w/u) f) (hc : 1 ≤ C) (hw : 0 ≤ w) (hu : 0 < u) (hn : n%2=1) :
    (∑ j : Upper N, ‖f j.1.1 j.1.2‖) ≤
      siteGain N η * (sizeFactor K C n b w * (1/((N:ℝ)*u))) := by
  exact (upperLe _ (fun i j => norm_nonneg (f i j))).trans
    ((h.gain hc (by positivity) hn).trans_eq (by unfold sizeFactor; ring))

theorem siteP (hL : Valid L) (h : ∀ s, Point (invs L s) η C)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M)
    (r : ℕ) (a : Fin k) (s : Bool) (l : List Bool) (hl : l.length ≤ r) :
    let K := P.K a
    SiteBound η l.length 1 (baseCost P C M r * rho N η)
      (fun j : Upper N => along (orderedPair K j.1.1 j.1.2)
        (entryTest A B (delta K j.1.1 j.1.2 s)) l L) := by
  intro K
  have he := (h false).pos
  have hm := (norm_nonneg _).trans hb
  have hc := (h false).const
  obtain ⟨hd,hp⟩ := pDerivativeCuts A B K L hL h ha hb l s
  have hh := (costMajor (M:=M) (C:=C) P r).2 a l.length hl
  have hu : pCost K C M l.length ≤ baseCost P C M r :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)
  have hr : 0 ≤ rho N η := by unfold rho; positivity
  have ht := mul_le_mul_of_nonneg_right hu hr
  refine ⟨mul_nonneg ((abs_nonneg _).trans (costMajor P r).1) hr,fun j => ?_,?_⟩
  · exact (hp _ _).trans ((show _ = pCost K C M l.length * rho N η by unfold rho; ring).le.trans ht)
  intro _ hn
  exact (hd.gainDiv hc hm he hn).trans (mul_le_mul_of_nonneg_left ht (by unfold siteGain; positivity))

theorem siteY (hL : Valid L) (h : ∀ s, Point (invs L s) η C) (hN : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (r : ℕ) (a : Fin k) (l : List Bool) (hl : l.length ≤ r) (hn : 0 < l.length) :
    let K := P.K a
    SiteBound η l.length 0 (baseCost P C M r * psi N η)
      (fun j : Upper N => along (orderedPair K j.1.1 j.1.2) (fluctuation P z A B) l L) := by
  intro K
  have he := (h false).pos
  have hm := (norm_nonneg _).trans hb
  have hc := (h false).const
  obtain ⟨hd,hp⟩ := (derivativeCuts P z A B K L hL h hN ha hb hz l).2 hn
  have hh := (costMajor (M:=M) (C:=C) P r).2 a l.length hl
  have hu : yCost P K C M l.length ≤ baseCost P C M r :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hh)
  have hr : 0 ≤ psi N η := by unfold psi; positivity
  have ht := mul_le_mul_of_nonneg_right hu hr
  refine ⟨mul_nonneg ((abs_nonneg _).trans (costMajor P r).1) hr,fun j => ?_,?_⟩
  · exact (hp _ _).2.2.2.1.trans ((show _ = yCost P K C M l.length * psi N η by
      unfold psi; ring).le.trans ht)
  intro h2 hodd
  have heq : ∀ i j, along (orderedPair K i j) (fluctuation P z A B) l L =
      mainPart P z A B (invs L) K l i j := by
    intro i j
    rw [(hp i j).2.1]
    have hs : proper l = [] := by
      have hl1 : l.length = 1 := by omega
      match l with
      | [] => rfl
      | _::[] => rfl
      | _::_::_ => simp at hl1
    simp [splitPart,hs]
  simp only [heq]
  apply (hd.gainDiv hc (mainCost_nonneg P hc hm) (by positivity) (by omega)).trans
  have hs := splitConstant_nonneg P K hc hm l.length
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) hr |>.trans ht)
    (by unfold siteGain; positivity)

#print axioms siteY
end PolynomialWigner.Paper45
