import PolynomialWigner.PencilSchurRepresentation
import PolynomialWigner.SchurPhysicalWordBounds
import PolynomialWigner.PhysicalWordAssembly

/-! Discharge the ordinary-word packet by the actual minimal Schur formula. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

namespace Pencil.SchurRepresentation
variable {k d N : ℕ} {P : Pencil k d} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}

 theorem physical_pair_eq (S : P.SchurRepresentation X) (E ηs ηt : ℝ)
    (hs : ηs≠0) (ht : ηt≠0) (B : InternalMatrix d) :
    P.physicalResolvent ((E:ℂ)+(ηs:ℂ)*Complex.I) X*physicalLift (n:=Fin N) B*
      P.physicalResolvent ((E:ℂ)+(ηt:ℂ)*Complex.I) X =
    physicalBlocks (schurHermitianResolvent S.D S.V S.H E ηs*fullPhysicalLift B*
      schurHermitianResolvent S.D S.V S.H E ηt) := by
  simp only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,Pencil.physicalResolvent,
    S.inverse_eq_schur E ηs hs,S.inverse_eq_schur E ηt ht]

 theorem physical_triple_eq (S : P.SchurRepresentation X) (E ηs ηt ηu : ℝ)
    (hs : ηs≠0) (ht : ηt≠0) (hu : ηu≠0) (B C : InternalMatrix d) :
    P.physicalResolvent ((E:ℂ)+(ηs:ℂ)*Complex.I) X*physicalLift (n:=Fin N) B*
      P.physicalResolvent ((E:ℂ)+(ηt:ℂ)*Complex.I) X*physicalLift (n:=Fin N) C*
      P.physicalResolvent ((E:ℂ)+(ηu:ℂ)*Complex.I) X =
    physicalBlocks (schurHermitianResolvent S.D S.V S.H E ηs*fullPhysicalLift B*
      schurHermitianResolvent S.D S.V S.H E ηt*fullPhysicalLift C*
      schurHermitianResolvent S.D S.V S.H E ηu) := by
  simp only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,Pencil.physicalResolvent,
    S.inverse_eq_schur E ηs hs,S.inverse_eq_schur E ηt ht,S.inverse_eq_schur E ηu hu]

/-- The ordinary word assumptions used by every actual cumulant cut follow
from the Schur representation, bounded fixed coefficients, the original
one-resolvent event, and the actual four-sign regular traces. -/
theorem regularWordCutBounds (z : EntryIndex k N → ℂ) (T : TwoResolventTraceData d)
    (S : P.SchurRepresentation (hermitianMatricesFromEntries z))
    (E η Z a b v M : ℝ) (hη : 0<η) (hηone : η≤1) (hZ : 1≤Z)
    (ha : 0≤a) (hb : 0≤b) (hv : 0≤v) (hM : 0≤M)
    (hargs : ∀ ζ, ζ=T.zs ∨ ζ=T.zt → ∃ t:ℝ,(t=η ∨ t= -η) ∧ ζ=(E:ℂ)+(t:ℂ)*Complex.I)
    (hD : L2ActionBound S.D a) (hDs : L2ActionBound S.D.conjTranspose a)
    (hV : L2ActionBound S.V v) (hVs : L2ActionBound S.V.conjTranspose v)
    (hB : ∀ B:InternalMatrix d, B=T.Ba ∨ B=T.Bb → L2ActionBound B b)
    (hdiag : ∀ i,‖((P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) (hermitianMatricesFromEntries z))⁻¹) i i‖≤M)
    (hsingle : ∀ (s:Bool) i j,‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖≤M)
    (htrace : ∀ B:InternalMatrix d, B=T.Ba ∨ B=T.Bb → ∀ s t:Bool,‖Matrix.trace
      ((P.evaluate ((E:ℂ)+((if s then -η else η):ℝ)*Complex.I) (hermitianMatricesFromEntries z))⁻¹*
        fullPhysicalLift B*
      (P.evaluate ((E:ℂ)+((if t then -η else η):ℝ)*Complex.I) (hermitianMatricesFromEntries z))⁻¹*
        (fullPhysicalLift (n:=Fin N) B).conjTranspose)‖≤(N:ℝ)*Z) :
    RegularWordCutBounds P T z M η Z
      ((d+1:ℝ)*schurRowConstant a v M*b)
      ((d+1:ℝ)*(schurPairHSConstant d a b v M)^2)
      ((d+1:ℝ)*schurRowConstant a v M*b*b*schurOperatorConstant a v)
      ((d+1:ℝ)*(schurPairHSConstant d a b v M*b*schurOperatorConstant a v)^2) := by
  let C := schurPairHSConstant d a b v M
  have hC : 0≤C := by unfold C schurPairHSConstant; positivity
  have hrow : 0≤schurRowConstant a v M := by unfold schurRowConstant; positivity
  have hop : 0≤schurOperatorConstant a v := by unfold schurOperatorConstant; positivity
  have hn (t : ℝ) (ht : t=η ∨ t= -η) : t≠0 := by
    rcases ht with rfl | rfl
    · exact hη.ne'
    · exact neg_ne_zero.mpr hη.ne'
  have hdiag' : ∀ i,‖schurHermitianResolvent S.D S.V S.H E η i i‖≤M := by
    intro i
    rw [←S.inverse_eq_schur E η hη.ne']
    exact hdiag i
  have hBb (B : InternalMatrix d) (hmem : B=T.Ba ∨ B=T.Bb) :
      L2ActionBound (fullPhysicalLift (n:=Fin N) B) b := l2ActionBound_fullPhysicalLift B b (hB B hmem)
  have hBs (B : InternalMatrix d) (hmem : B=T.Ba ∨ B=T.Bb) :
      L2ActionBound (fullPhysicalLift (n:=Fin N) B).conjTranspose b := (hBb B hmem).conjTranspose hb
  have hp (s t : ℝ) (hs : s=η ∨ s= -η) (ht : t=η ∨ t= -η)
      (B : InternalMatrix d) (hmem : B=T.Ba ∨ B=T.Bb) :
      rectangularHS (schurHermitianResolvent S.D S.V S.H E s*fullPhysicalLift B*
        schurHermitianResolvent S.D S.V S.H E t)≤C*Real.sqrt N*Real.sqrt Z/η := by
    apply schur_full_pair_hs_scale S.H S.hermitian_H S.D S.V E η a v M hη hηone hM
      S.hermitian_D hD hDs hV hdiag' (fullPhysicalLift B) b Z s t ha hb hv hZ hs ht (hBb B hmem) (hBs B hmem)
    intro u w
    have hu : (if u then -η else η)≠0 := by cases u <;> simp [hη.ne']
    have hw : (if w then -η else η)≠0 := by cases w <;> simp [hη.ne']
    rw [←S.inverse_eq_schur E _ hu,←S.inverse_eq_schur E _ hw]
    exact htrace B hmem u w
  apply T.regularWordCutBounds_of_words P z M η Z _ _ _ _ hsingle
  · intro zs zt hzs hzt B hmem i j
    obtain ⟨s,hs,rfl⟩ := hargs zs hzs
    obtain ⟨t,ht,rfl⟩ := hargs zt hzt
    rw [S.physical_pair_eq E s t (hn s hs) (hn t ht) B]
    have hh := physical_block_norm_le
      (schurHermitianResolvent S.D S.V S.H E s*fullPhysicalLift B*schurHermitianResolvent S.D S.V S.H E t)
      (schurRowConstant a v M*b/η) (by positivity)
      (fun u w=>hermitian_schur_pair_entry_bound S.H S.hermitian_H E η s t hη hηone hs ht
        S.D (fullPhysicalLift B) S.V S.hermitian_D a v M b hM hb hDs hV (hBs B hmem) hdiag' u w) i j
    apply hh.trans_eq
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    ring
  · intro zs zt hzs hzt B hmem
    obtain ⟨s,hs,rfl⟩ := hargs zs hzs
    obtain ⟨t,ht,rfl⟩ := hargs zt hzt
    rw [S.physical_pair_eq E s t (hn s hs) (hn t ht) B]
    exact physical_energy_of_hs_scale _ C Z η hC (zero_le_one.trans hZ) hη (hp s t hs ht B hmem)
  · intro zs zt zu hzs hzt hzu B F hmem hmemF i j
    obtain ⟨s,hs,rfl⟩ := hargs zs hzs
    obtain ⟨t,ht,rfl⟩ := hargs zt hzt
    obtain ⟨u,hu,rfl⟩ := hargs zu hzu
    rw [S.physical_triple_eq E s t u (hn s hs) (hn t ht) (hn u hu) B F]
    have hh := physical_block_norm_le
      (schurHermitianResolvent S.D S.V S.H E s*fullPhysicalLift B*schurHermitianResolvent S.D S.V S.H E t*
        fullPhysicalLift F*schurHermitianResolvent S.D S.V S.H E u)
      (schurRowConstant a v M*b*b*schurOperatorConstant a v/η^2) (by positivity)
      (fun i j=>hermitian_schur_triple_entry_bound S.H S.hermitian_H E η s t u hη hηone hs ht hu
        S.D (fullPhysicalLift B) (fullPhysicalLift F) S.V S.hermitian_D a v M b b ha hv hM hb hb
        hD hDs hV hVs (hBs B hmem) (hBs F hmemF) hdiag' i j) i j
    apply hh.trans_eq
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    ring
  · intro zs zt zu hzs hzt hzu B F hmem hmemF
    obtain ⟨s,hs,rfl⟩ := hargs zs hzs
    obtain ⟨t,ht,rfl⟩ := hargs zt hzt
    obtain ⟨u,hu,rfl⟩ := hargs zu hzu
    rw [S.physical_triple_eq E s t u (hn s hs) (hn t ht) (hn u hu) B F]
    have hh := hermitian_schur_triple_hs_scale S.H S.hermitian_H E η s t u N Z C a v b
      hη hηone hu ha hv hb S.D (fullPhysicalLift B) (fullPhysicalLift F) S.V hD hV hVs
      (hBs F hmemF) (hp s t hs ht B hmem)
    have he := physical_energy_of_hs_scale _ (C*b*schurOperatorConstant a v) Z (η^2)
      (by positivity) (zero_le_one.trans hZ) (sq_pos_of_pos hη) hh
    simpa only [←pow_mul,show 2*2=4 by decide] using he

end Pencil.SchurRepresentation
end PolynomialWigner
