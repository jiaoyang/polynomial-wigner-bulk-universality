import PolynomialWigner.SeparatedMixedDerivatives

/-! Genuine mixed coefficient extraction from a product of simple coordinate
zeros. This supplies the diagonal coefficient calculation in the sine-kernel
boundary formula, without a formal differentiation assumption. -/
noncomputable section
open scoped BigOperators Topology
open Filter Set
namespace PolynomialWigner
open CMS

/-- Differentiating each distinct vanishing coordinate once extracts the
remaining analytic factor on their common zero set. -/
theorem wordDerivative_vanishing_product {d : ℕ} (w : List (Fin d)) (hw : w.Nodup)
    {U : Set (Point d)} (hU : IsOpen U) (H : Point d → ℂ)
    (hH : AnalyticOnNhd ℂ H U) (v z : Point d) (hz : z∈U)
    (hzero : ∀j∈w,z j=v j) :
    wordDerivative w (fun u => H u * ∏j∈w.toFinset,(u j-v j)) z = H z := by
  classical
  induction w generalizing H z with
  | nil => simp [wordDerivative]
  | cons i w ih =>
    have hin : i∉w := (List.nodup_cons.mp hw).1
    have hwn := (List.nodup_cons.mp hw).2
    have hzi : z i=v i := hzero i (by simp)
    let H' : Point d → ℂ := fun u => H u*(u i-v i)
    have hH' : AnalyticOnNhd ℂ H' U := fun u hu =>
      (hH u hu).mul ((analyticAt_coord u i).sub analyticAt_const)
    have heq : (fun u => H u*∏j∈(i::w).toFinset,(u j-v j)) =
        fun u => H' u*∏j∈w.toFinset,(u j-v j) := by
      funext u
      rw [List.toFinset_cons,Finset.prod_insert (show i∉w.toFinset by simpa using hin)]
      dsimp [H']
      ring
    rw [heq,wordDerivative]
    unfold coordDeriv
    have hcont : Continuous (fun t : ℂ => Function.update z i t) :=
      continuous_const.update i continuous_id
    have hnhds : ∀ᶠ t in nhds (z i),Function.update z i t∈U := by
      have ht : Tendsto (fun t : ℂ => Function.update z i t) (nhds (z i)) (nhds z) := by
        simpa using hcont.tendsto (z i)
      exact ht.eventually (hU.mem_nhds hz)
    have he : (fun t : ℂ => wordDerivative w
        (fun u => H' u*∏j∈w.toFinset,(u j-v j)) (Function.update z i t)) =ᶠ[nhds (z i)]
        fun t => H (Function.update z i t)*(t-v i) := by
      filter_upwards [hnhds] with t ht
      rw [ih hwn H' hH' _ ht]
      · simp [H']
      · intro j hj
        rw [Function.update_of_ne (by intro h; subst j; exact hin hj)]
        exact hzero j (by simp [hj])
    rw [he.deriv_eq]
    have hd : DifferentiableAt ℂ (fun t : ℂ => H (Function.update z i t)) (z i) := by
      have hdu : DifferentiableAt ℂ H (Function.update z i (z i)) := by
        simpa using (hH z hz).differentiableAt
      exact hdu.comp (z i) (hasFDerivAt_update z (z i)).differentiableAt
    have hzup : Function.update z i (v i)=z := by rw [← hzi]; simp
    simpa only [id_eq,hzi,sub_self,mul_zero,mul_one,zero_add,hzup] using
      (hd.hasDerivAt.mul ((hasDerivAt_id (z i)).sub_const (v i))).deriv

/-- Coordinate words agree with actual Fréchet jets locally, so a global
analyticity hypothesis is unnecessary for meromorphic quotient formulas. -/
theorem wordDerivative_eq_coordinateJet_on {d : ℕ} (w : List (Fin d))
    {U : Set (Point d)} (hU : IsOpen U) (f : Point d → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (z : Point d) (hz : z∈U) :
    wordDerivative w f z = coordinateJet w.length f z w.get := by
  induction w generalizing z with
  | nil => simp [wordDerivative,coordinateJet]
  | cons i w ih =>
    have heq : wordDerivative w f =ᶠ[nhds z]
        fun y => coordinateJet w.length f y w.get :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) ih
    rw [wordDerivative,coordDeriv_congr_nhds heq,coordDeriv_coordinateJet (hf z hz)]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

/-- The full genuine mixed derivative of a coordinate monomial times an
analytic factor is exactly that factor at the vertex. -/
theorem iteratedFDeriv_vanishing_product {d : ℕ}
    {U : Set (Point d)} (hU : IsOpen U) (H : Point d → ℂ)
    (hH : AnalyticOnNhd ℂ H U) (v : Point d) (hv : v∈U) :
    iteratedFDeriv ℂ d (fun u => H u*∏j,(u j-v j)) v
      (fun i => Pi.single i 1) = H v := by
  classical
  have ha : AnalyticOnNhd ℂ (fun u => H u*∏j,(u j-v j)) U := by
    intro u hu
    exact (hH u hu).mul (Finset.analyticAt_prod _ (fun j _ =>
      (analyticAt_coord u j).sub analyticAt_const))
  have h := wordDerivative_vanishing_product (List.finRange d) (List.nodup_finRange d)
    hU H hH v v hv (by simp)
  simp only [List.toFinset_finRange] at h
  rw [wordDerivative_eq_coordinateJet_on _ hU _ ha _ hv] at h
  simp only [coordinateJet] at h
  convert h using 1 <;> simp [List.length_finRange,List.get_finRange]
  have hcast (n : ℕ) (hn : n=d) :
      (iteratedFDeriv ℂ n (fun u => H u*∏j,(u j-v j)) v
        (fun k => Pi.single (Fin.cast hn k) 1)) =
      iteratedFDeriv ℂ d (fun u => H u*∏j,(u j-v j)) v (fun i => Pi.single i 1) := by
    subst n
    rfl
  exact (hcast _ List.length_finRange).symm

end PolynomialWigner
