import PolynomialWigner.ProfileDysonQuadratic

/-! A genuine solution of the nonlinear profile Dyson equation is constructed
by contraction around the stable constant-profile solution. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

 theorem Pencil.profile_dyson_of_quadratic_equation (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (A M : InternalMatrix d)
    (hM : (A-L.variance M)*M=1) (Δ : Fin (N+1)→InternalMatrix d)
    (hΔ : L.profileStability v M Δ = L.profileDysonForce v M+
      L.profileDysonLinear v M Δ+L.profileDysonBilinear v M Δ Δ) :
    ∀i,(A-L.profileVariance v (fun j=>M+Δ j) i)*(M+Δ i)=1 := by
  intro i
  have hleft : M*(A-L.variance M)=1 := Matrix.mul_eq_one_comm.mp hM
  have hv : L.profileVariance v (fun j=>M+Δ j) i =
      L.variance M+L.diagonalProfileCorrection v (fun _=>M) i+L.profileVariance v Δ i := by
    have hh := congrFun ((L.profileVarianceLM v).map_add (fun _=>M) Δ) i
    simpa only [Pencil.profileVarianceLM_apply,Pi.add_apply,Pencil.profileVariance,
      blockVectorMean_const] using hh
  have hd := congrFun hΔ i
  change Δ i-M*L.profileVariance v Δ i*M =
    M*L.diagonalProfileCorrection v (fun _=>M) i*M+
      M*L.diagonalProfileCorrection v (fun _=>M) i*Δ i+
        M*L.profileVariance v Δ i*Δ i at hd
  have he : M*((A-L.profileVariance v (fun j=>M+Δ j) i)*(M+Δ i))=M := by
    rw [hv]
    calc
      _ = (M*(A-L.variance M))*(M+Δ i) -
        (M*L.diagonalProfileCorrection v (fun _=>M) i*M+
          M*L.diagonalProfileCorrection v (fun _=>M) i*Δ i+
          M*L.profileVariance v Δ i*Δ i+M*L.profileVariance v Δ i*M) := by noncomm_ring
      _ = M := by
        rw [hleft,one_mul,← (sub_eq_iff_eq_add.mp hd)]
        abel
  have he' := congrArg (fun B=>(A-L.variance M)*B) he
  simpa only [←mul_assoc,hM,one_mul] using he'

/-- The radius is explicit. Every input is linear stability or a norm bound;
no solution of the perturbed equation is assumed. -/
theorem Pencil.exists_profileDyson_of_bounded_inverse (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (A M : InternalMatrix d)
    (hM : (A-L.variance M)*M=1)
    (Q : (Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d))
    (hQR : ∀T,L.profileStability v M (Q T)=T)
    {C m δ r : ℝ} (hC : 0≤C) (hm : 0≤m) (hδ : 0≤δ) (hr : 0≤r)
    (hQ : ∀T,‖Q T‖≤C*‖T‖) (hMb : ‖M‖≤m)
    (hcor : ∀T,‖L.diagonalProfileCorrection v T‖≤δ*‖T‖)
    (hforce : C*((d+1:ℝ)^2*m^3*δ)≤r/2)
    (hsmall : C*((d+1:ℝ)^2*m^2*δ+
      2*((d+1:ℝ)^2*m*(‖L.varianceCLM‖+δ))*r)≤1/2) :
    ∃R : Fin (N+1)→InternalMatrix d,
      ‖R-(fun _=>M)‖≤r ∧ ∀i,(A-L.profileVariance v R i)*R i=1 := by
  obtain ⟨Δ,hΔ,hfix⟩ := exists_quadratic_fixedPoint Q
    (L.profileDysonLinear v M) (L.profileDysonBilinear v M) (L.profileDysonForce v M)
    hC (show 0≤(d+1:ℝ)^2*m^2*δ by positivity)
    (show 0≤(d+1:ℝ)^2*m*(‖L.varianceCLM‖+δ) by positivity) hr hQ
    (L.profileDysonLinear_norm_le v M hm hδ hMb hcor)
    (L.profileDysonBilinear_norm_le v M hm hδ hMb hcor)
    (L.profileDysonForce_norm_le v M hm hδ hMb hcor) hforce hsmall
  refine ⟨fun i=>M+Δ i,?_,?_⟩
  · have he : (fun i=>M+Δ i)-(fun _=>M)=Δ := by
      funext i
      simp only [Pi.sub_apply,add_sub_cancel_left]
    rw [he]
    exact hΔ
  · apply L.profile_dyson_of_quadratic_equation v A M hM Δ
    calc
      _ = L.profileStability v M (Q (L.profileDysonForce v M+
        L.profileDysonLinear v M Δ+L.profileDysonBilinear v M Δ Δ)) :=
          congrArg (L.profileStability v M) hfix.symm
      _ = _ := hQR _

end PolynomialWigner
