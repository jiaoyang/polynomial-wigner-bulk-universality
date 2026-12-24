import PolynomialWigner.WignerDiagonalConcentration
import PolynomialWigner.SchurLinearConcentration

/-! One simultaneous concentration event for every actual Schur source on a
polynomial spectral grid. Coefficients retain their actual random minor norm. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 def SchurConcentrationAt (L : Pencil k d) (z : ℂ) (u : ℝ) (ω : Ω) : Prop :=
    (∀ (i : Fin (N+1)) (α γ : Fin (d+1)),
      ‖L.physicalRandomPart (fun r=>W.X (N+1) r ω) i i α γ‖≤u/Real.sqrt ((N+1:ℕ):ℝ)) ∧
    (∀ (i : Fin (N+1)) (α γ : Fin (d+1)),
      ‖W.minorSelfEnergyFluctuation L z i ω α γ‖≤
        u*Real.sqrt (W.minorSelfEnergyCoefficientEnergy L z i α γ ω)/((N+1:ℕ):ℝ)) ∧
    (∀ (i : Fin (N+1)) (j : Fin N) (α γ : Fin (d+1)),
      ‖W.minorLinearSource L z i j ω α γ‖≤
        u*Real.sqrt (linearCoefficientEnergy (L.minorLinearCoefficient
          (L.physicalResolvent z (inputMinor (fun r=>W.X (N+1) r ω) i)) j α γ))/
            Real.sqrt ((N+1:ℕ):ℝ))

 theorem schurConcentrationAt_uniform_grid (L : Pencil k d)
    (ι : ℕ→Type*) [∀ N,Fintype (ι N)] (z : (N : ℕ)→ι N→ℂ)
    (b : ℕ) (K : ℝ) (hK : 0≤K)
    (hcard : ∀ᶠ N in atTop,(Fintype.card (ι N):ℝ)≤K*(N:ℝ)^b)
    (ε D : ℝ) (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ¬∀t : ι N,W.SchurConcentrationAt (N:=N) L (z N t) ((N:ℝ)^ε) ω}≤
        ENNReal.ofReal ((N:ℝ)^(-D)) := by
  classical
  let τ := fun N=>ι N × Fin (N+1) × Fin N × Fin (d+1) × Fin (d+1)
  have hc : ∀ᶠ N in atTop,(Fintype.card (τ N):ℝ)≤
      (2*K*(d+1:ℝ)^2)*(N:ℝ)^(b+2) := by
    filter_upwards [hcard,Filter.eventually_ge_atTop 1] with N hN hN1
    have hn : (N+1:ℝ)≤2*(N:ℝ) := by exact_mod_cast (show N+1≤2*N by omega)
    calc
      _ = (Fintype.card (ι N):ℝ)*((N+1:ℝ)*(N:ℝ)*(d+1:ℝ)^2) := by
        simp only [τ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ (K*(N:ℝ)^b)*((2*(N:ℝ))*(N:ℝ)*(d+1:ℝ)^2) := by gcongr
      _ = _ := by rw [pow_add]; ring
  let zz := fun N (t : τ N)=>z N t.1
  let ii := fun N (t : τ N)=>t.2.1
  let jj := fun N (t : τ N)=>t.2.2.1
  let aa := fun N (t : τ N)=>t.2.2.2.1
  let gg := fun N (t : τ N)=>t.2.2.2.2
  have hD' : 0<D+1 := by linarith
  have hdi := W.physicalRandomPart_diagonal_uniform_event L τ ii aa gg (b+2)
    (2*K*(d+1:ℝ)^2) (by positivity) hc ε (D+1) hε hD'
  have hqu := W.minorSelfEnergyFluctuation_uniform_event L τ zz ii aa gg (b+2)
    (2*K*(d+1:ℝ)^2) (by positivity) hc ε (D+1) hε hD'
  have hli := W.minorLinearSource_uniform_event L τ zz ii jj aa gg (b+2)
    (2*K*(d+1:ℝ)^2) (by positivity) hc ε (D+1) hε hD'
  filter_upwards [hdi,hqu,hli,Filter.eventually_ge_atTop 3] with N hdi hqu hli hN
  let A : Set Ω := {ω | ∃t : τ N,(N:ℝ)^ε/Real.sqrt ((N+1:ℕ):ℝ)<
      ‖L.physicalRandomPart (fun r=>W.X (N+1) r ω) (ii N t) (ii N t) (aa N t) (gg N t)‖}
  let B : Set Ω := {ω | ∃t : τ N,(N:ℝ)^ε*
      Real.sqrt (W.minorSelfEnergyCoefficientEnergy L (zz N t) (ii N t) (aa N t) (gg N t) ω)/
        ((N+1:ℕ):ℝ)<‖W.minorSelfEnergyFluctuation L (zz N t) (ii N t) ω (aa N t) (gg N t)‖}
  let C : Set Ω := {ω | ∃t : τ N,(N:ℝ)^ε*
      Real.sqrt (linearCoefficientEnergy (L.minorLinearCoefficient
        (L.physicalResolvent (zz N t) (inputMinor (fun r=>W.X (N+1) r ω) (ii N t)))
          (jj N t) (aa N t) (gg N t)))/Real.sqrt ((N+1:ℕ):ℝ)<
            ‖W.minorLinearSource L (zz N t) (ii N t) (jj N t) ω (aa N t) (gg N t)‖}
  have hsub : {ω | ¬∀t : ι N,W.SchurConcentrationAt (N:=N) L (z N t) ((N:ℝ)^ε) ω}⊆(A∪B)∪C := by
    intro ω hω
    by_contra hnot
    have hA : ω∉A := fun h=>hnot (Or.inl (Or.inl h))
    have hB : ω∉B := fun h=>hnot (Or.inl (Or.inr h))
    have hC : ω∉C := fun h=>hnot (Or.inr h)
    apply hω
    intro t
    refine ⟨?_,?_,?_⟩
    · intro i α γ
      by_contra hh
      exact hA ⟨(t,i,⟨0,by omega⟩,α,γ),lt_of_not_ge hh⟩
    · intro i α γ
      by_contra hh
      exact hB ⟨(t,i,⟨0,by omega⟩,α,γ),lt_of_not_ge hh⟩
    · intro i j α γ
      by_contra hh
      exact hC ⟨(t,i,j,α,γ),lt_of_not_ge hh⟩
  have hsum : μ ((A∪B)∪C)≤ENNReal.ofReal ((N:ℝ)^(-(D+1)))+
      ENNReal.ofReal ((N:ℝ)^(-(D+1)))+ENNReal.ofReal ((N:ℝ)^(-(D+1))) :=
    (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hdi hqu)) hli)
  apply (measure_mono hsub).trans (hsum.trans ?_)
  have hp : 0≤(N:ℝ)^(-(D+1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [←ENNReal.ofReal_add hp hp,←ENNReal.ofReal_add (add_nonneg hp hp) hp]
  apply ENNReal.ofReal_le_ofReal
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    _ = 3*((N:ℝ)^(-(D+1))) := by ring
    _ ≤ (N:ℝ)*((N:ℝ)^(-(D+1))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hp
    _ = _ := by
      rw [show -(D+1)=-D-1 by ring,Real.rpow_sub hn,Real.rpow_one]
      field_simp

end WignerInput
end PolynomialWigner
