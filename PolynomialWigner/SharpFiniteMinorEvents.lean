import PolynomialWigner.DeletedEntrywiseBounds
import PolynomialWigner.MinorSharpPowerBounds
import PolynomialWigner.SharpOrdinaryEvents

/-! One original-resolvent event controls all minors obtained by deleting at
most a fixed number of rows. No union over deleted sets is needed. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P} {E δ : ℝ}

 theorem SharpOrdinaryEntrywiseLaw.finiteMinorTail
    (h : SharpOrdinaryEntrywiseLaw W P D E δ) {p : NCPolynomial k} (hP : P.Realizes p)
    (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀z : ℂ,|z.re-E| ≤ δ→0 < |z.im|→|z.im| ≤ 1→‖(D.M z)⁻¹‖ ≤ Q)
    (q : ℕ) {γ ε s : ℝ} (hγ : 0 < γ) (hγone : γ ≤ 1) (hε : 0 < ε) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃z : ℂ,∃S : Finset (Fin N),∃i j : Fin N,
        |z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧ S.card ≤ q ∧ i∉S ∧ j∉S ∧
        ((N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) <
          ‖P.deletedResolvent z (fun r=>W.X N r ω) S i j-(if i=j then D.M z else 0)‖ ∨
          2*Q < ‖P.deletedInverseDiagonal z (fun r=>W.X N r ω) S i‖)} ≤
        ENNReal.ofReal ((N:ℝ)^(-s)) := by
  let e := min (ε/2) (γ/8)
  have he : 0 < e := by dsimp [e]; positivity
  have heε : e < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have heγ : e-γ/2 < 0 := by have hh := min_le_right (ε/2) (γ/8); dsimp [e]; linarith
  have hsmall := eventually_nat_rpow_negative_small heγ ((d+1:ℝ)^2*(2:ℝ)^q*Q)
    (by norm_num : (0:ℝ) < 1/2)
  have hconst := eventually_nat_rpow_mul_constant_le heε ((2:ℝ)^q)
  filter_upwards [h.signed_physicalTail hγ hγone he hs,hsmall,hconst,eventually_ge_atTop 1]
    with N hN hsmall hconst hN1
  apply (measure_mono ?_).trans hN
  rintro ω ⟨z,S,i,j,hre,him,hu,hcard,hi,hj,hbad⟩
  refine ⟨z,hre,him,hu,?_⟩
  apply lt_of_not_ge
  intro hclose
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hη : 0 < |z.im| := (Real.rpow_pos_of_pos hn _).trans_le him
  have hz : z.im≠0 := abs_pos.mp hη
  let b := (N:ℝ)^e/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbpow : b ≤ (N:ℝ)^(e-γ/2) := squareRootScale_le_lowerHeight hn him
  have hp : (2:ℝ)^S.card ≤ (2:ℝ)^q := pow_le_pow_right₀ (by norm_num) hcard
  have hQz := hQ z hre hη hu
  have hsS : (d+1:ℝ)^2*((2:ℝ)^S.card*b)*‖(D.M z)⁻¹‖ ≤ 1/2 := by
    apply le_trans _ hsmall
    calc
      _ ≤ (d+1:ℝ)^2*((2:ℝ)^q*((N:ℝ)^(e-γ/2)))*Q := by gcongr
      _ = _ := by ring
  have hentry := P.deletedResolvent_entrywise_bound hP D z hz (fun r=>W.X N r ω)
    (fun r=>W.hermitian N r ω) b hb hclose S hsS i j hi hj
  have hinverse := P.deletedInverseDiagonal_bound hP D z hz (fun r=>W.X N r ω)
    (fun r=>W.hermitian N r ω) b hb hclose S hsS i hi
  have hentry' : ‖P.deletedResolvent z (fun r=>W.X N r ω) S i j-(if i=j then D.M z else 0)‖ ≤
      (N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) := by
    apply hentry.trans
    calc
      (2:ℝ)^S.card*b ≤ (2:ℝ)^q*b := mul_le_mul_of_nonneg_right hp hb
      _ = ((2:ℝ)^q*(N:ℝ)^e)/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) := by dsimp [b]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hconst (by positivity)
  rcases hbad with hbad|hbad
  · exact (not_lt_of_ge hentry') hbad
  · exact (not_lt_of_ge (hinverse.trans (mul_le_mul_of_nonneg_left hQz (by norm_num)))) hbad

 theorem SharpOrdinaryEntrywiseLaw.mono_width
    (h : SharpOrdinaryEntrywiseLaw W P D E δ) {δ' : ℝ} (hδ : δ' ≤ δ) :
    SharpOrdinaryEntrywiseLaw W P D E δ' := by
  intro γ hγ hγone ε hε s hs
  filter_upwards [h γ hγ hγone ε hε s hs] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨z,hre,hrest⟩
  exact ⟨z,hre.trans hδ,hrest⟩

 theorem RegularRectangleControl.inverse_bound_signed (R : RegularRectangleControl D E)
    {z : ℂ} (hre : |z.re-E| ≤ R.width) (hη : 0 < |z.im|) (hu : |z.im| ≤ 1) :
    ‖(D.M z)⁻¹‖ ≤ R.inverseConstant := by
  have hupper {w : ℂ} (hre : |w.re-E| ≤ R.width) (him : 0 < w.im) (hu : w.im ≤ 1) :
      ‖(D.M w)⁻¹‖ ≤ R.inverseConstant := by
    have hw : w∈spectralRectangle (E-R.width) (E+R.width) w.im 1 :=
      ⟨⟨by linarith [(abs_le.mp hre).1],by linarith [(abs_le.mp hre).2]⟩,le_rfl,hu⟩
    simpa only [mul_one] using (R.regular w.im 1 him le_rfl w hw).2.1
  by_cases hz : 0 < z.im
  · exact hupper hre hz (by simpa only [abs_of_pos hz] using hu)
  · have hz' : z.im < 0 := by have hh := abs_pos.mp hη; rcases lt_or_gt_of_ne hh with hh|hh; exact hh; contradiction
    have hh := hupper (w:=star z) (by simpa using hre)
      (by simpa using neg_pos.mpr hz') (by simpa only [Complex.star_def,Complex.conj_im,abs_of_neg hz'] using hu)
    simpa only [D.reflection,← Matrix.conjTranspose_nonsing_inv,Matrix.norm_conjTranspose] using hh

end PolynomialWigner
