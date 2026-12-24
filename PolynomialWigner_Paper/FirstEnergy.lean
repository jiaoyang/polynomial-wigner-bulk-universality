import PolynomialWigner_Paper.Energy

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M u w : ℝ} {K : InternalMatrix d} {b : ℕ}
    (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d) {L : PairMatrix d N}
set_option maxHeartbeats 1150000

theorem Main.energy {f : Fin N → Fin N → ℂ}
    (h : Main η C K 1 b (w/u) f) (hc : 1 ≤ C) (hw : 0 ≤ w) (hu : 0 < u) :
    Energy (sizeFactor K C 1 b w * (1/((N:ℝ)*u)) * Real.sqrt ((N:ℝ)/η))
      (fun j : Upper N => f j.1.1 j.1.2) := by
  obtain ⟨l,hl,he,hf⟩ := h
  have hd := dimC_pos (d:=d)
  have hk := chainConstant_pos (d:=d) hc
  let T := dimC d * (N:ℝ)⁻¹ * ‖K‖ * (chainConstant d C * Real.sqrt ((N:ℝ)/η) * (w/u))
  have ht : 0 ≤ T := by unfold T; positivity
  simp only [hf]
  apply Energy.mono (b:=l.length*T)
  case hbc =>
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) ht).trans_eq
      (by unfold T sizeFactor; ring)
  clear hl hf
  induction l with
  | nil => constructor <;> simp
  | cons c l ih =>
    obtain ⟨h1,v,h2,h3⟩ := he c List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,
      add_comm ((l.length:ℝ)*T)]
    apply Energy.add _ (ih (fun a ha => he a (List.mem_cons_of_mem _ ha)))
    apply (singleCycleEnergy K c hc h3 h1).mono
    unfold T
    gcongr

theorem orderedEnergies (hL : Valid L) (h : ∀ s, Point (invs L s) η C)
    (hN : 1 ≤ (N:ℝ)*η) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (a : Fin k) (s : Bool) :
    let K := P.K a
    Energy (baseCost P C M 1 * rho N η * Real.sqrt ((N:ℝ)/η))
      (fun j : Upper N => entryTest A B (delta K j.1.1 j.1.2 s) L) ∧
    Energy (baseCost P C M 1 * psi N η * Real.sqrt ((N:ℝ)/η))
      (fun j : Upper N => along (orderedPair K j.1.1 j.1.2) (fluctuation P z A B) [s] L) := by
  intro K
  have he := (h false).pos
  have hm := (norm_nonneg _).trans hb
  have hc := (h false).const
  have hh := (costMajor (M:=M) (C:=C) P 1).2 a
  have hr : 0 ≤ rho N η := by unfold rho; positivity
  have ht : 0 ≤ psi N η := by unfold psi; positivity
  constructor
  · have hu : pCost K C M 0 ≤ baseCost P C M 1 :=
      (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hh 0 (by decide)))
    have h0 := (pDerivativeCuts A B K L hL h ha hb [] s).1
    exact (h0.energy hc hm he).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu hr) (Real.sqrt_nonneg _))
  have hu : yCost P K C M 1 ≤ baseCost P C M 1 :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hh 1 le_rfl))
  obtain ⟨hd,hp⟩ := (derivativeCuts P z A B K L hL h hN ha hb hz [s]).2 (by simp)
  have heq (i j : Fin N) : along (orderedPair K i j) (fluctuation P z A B) [s] L =
      mainPart P z A B (invs L) K [s] i j := by
    rw [(hp i j).2.1]; simp [splitPart,proper]
  simp only [heq]
  exact (hd.energy hc (mainCost_nonneg P hc hm) (by positivity)).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (splitConstant_nonneg P K hc hm 1)).trans hu)
      ht) (Real.sqrt_nonneg _))

theorem actualEnergies (hL : Valid L) (h : ∀ s, Point (invs L s) η C)
    (hN : 1 ≤ (N:ℝ)*η) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (a : Fin k) (s : Bool) :
    let b := baseCost P C M 1
    Energy (2*(b * rho N η * Real.sqrt ((N:ℝ)/η)))
      (fun j : Upper N => entryTest A B (physicalEntryDirection P.K (a,j) s) L) ∧
    Energy (2*(b * psi N η * Real.sqrt ((N:ℝ)/η)))
      (fun j : Upper N => along (realDirections P a j) (fluctuation P z A B) [s] L) := by
  intro b
  have he := orderedEnergies P z A B hL h hN ha hb hz a
  let c := fun t (j : Upper N) => coeff (a,j) s t
  have hc (t) (j : Upper N) : ‖c t j‖ ≤ 1 := coeffNorm _ _ _
  rw [two_mul,two_mul]
  constructor
  · convert (((he false).1.phase (hc false)).add ((he true).1.phase (hc true))) using 1
    funext j
    exact entryComponents P A B L hL (a,j) s []
  · convert (((he false).2.phase (hc false)).add ((he true).2.phase (hc true))) using 1
    funext j
    exact alongComponents (combinesActual P (a,j)) (smoothY P z A B) [s] L hL

#print axioms actualEnergies
end PolynomialWigner.Paper45
