import PolynomialWigner_Paper.WindowLimit

noncomputable section
open Filter Matrix MeasureTheory
open scoped Topology
namespace PolynomialWigner.Paper45
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
  (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {β : Beta}
  (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1500000
local instance matrixMS {m n : Type*} :
    MeasurableSpace (Matrix m n ℂ) := inferInstanceAs (MeasurableSpace (m → n → ℂ))
local instance matrixBS {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))

theorem liftContinuous :
    Continuous (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => S.schurLift X) := by
  apply continuous_matrix
  intro a j
  have he (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
      S.schurLift X a j = evalMatrix (S.liftPolynomial ((distinguishedIndexEquiv κ).symm a.1) ()) X a.2 j := by
    unfold Pencil.PolynomialSchurRealization.schurLift
    rw [← S.liftPolynomial_eval]
    rfl
  simp only [he]
  exact (evalMatrix_continuous _).matrix_elem _ _

theorem traceWindowMeasurable (B : InternalMatrix (Fintype.card κ)) (E η : ℝ) (n : ℕ) :
    Measurable (fun ω =>
      let X := fun r => W.X N r ω
      traceWindow (evalMatrix p X) (S.schurLift X) B E η n) := by
  let T := Fin k → Matrix (Fin N) (Fin N) ℂ
  letI : BorelSpace T := inferInstanceAs (BorelSpace (Fin k → Fin N → Fin N → ℂ))
  let D := fun X : T => cutoffDen (evalMatrix p X) E η n
  let A := kronecker B (1 : Matrix (Fin N) (Fin N) ℂ)
  have hD : Continuous D := by
    unfold D cutoffDen
    exact continuous_const.add ((continuous_const.smul
      ((evalMatrix_continuous p).sub continuous_const)).pow _ |>.pow _)
  have hX : Measurable (fun ω r => W.X N r ω) := by
    exact measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun i =>
      measurable_pi_lambda _ fun j => W.measurable_entry N r i j
  let Z := fun y : T × ℂ => S.schurLift y.1 *
    ((n:ℂ) • (y.2 • (D y.1).adjugate)) * (S.schurLift y.1)ᴴ
  have hZ : Continuous Z := by
    have hv := (liftContinuous (N:=N) S).comp (continuous_fst (Y:=ℂ))
    exact (hv.matrix_mul (continuous_const.smul (continuous_snd.smul
      (hD.matrix_adjugate.comp continuous_fst)))).matrix_mul hv.matrix_conjTranspose
  have hc : Continuous (fun y => (trace (Z y * A * Z y * Aᴴ)).re) :=
    Complex.continuous_re.comp (((hZ.matrix_mul continuous_const).matrix_mul hZ).matrix_mul
      continuous_const).matrix_trace
  have hm := hc.measurable.comp (hX.prodMk ((hD.matrix_det.measurable.comp hX).inv))
  simp only [traceWindow,cutoff,Matrix.inv_def,Ring.inverse_eq_inv]
  exact hm

theorem actualError_measurable (E : ℝ) (Q : InternalMatrix (Fintype.card κ)) (N : ℕ) :
    Measurable (actualError S hp W E Q N) := by
  by_cases hn : N = 0
  · subst N
    have hz : actualError S hp W E Q 0 = fun _ => 0 := by
      funext ω
      simp [actualError,windowError]
    rw [hz]
    exact measurable_const
  have hη : 0 < etaStar N := Real.rpow_pos_of_pos (by positivity) _
  let X := fun ω r => W.X N r ω
  let hX := fun ω r => W.hermitian N r ω
  let H : ∀ ω, (evalMatrix p (X ω)).IsHermitian := fun ω => hp N (X ω) (hX ω)
  let f := fun (B : InternalMatrix (Fintype.card κ)) ω =>
    testMass (fun i => (H ω).eigenvalues i - E) (etaStar N)
      (S.overlapEigenvectors hp (X ω) (hX ω)) B
  have hf (B) : Measurable (f B) := by
    apply measurable_of_tendsto_metrizable (traceWindowMeasurable (N:=N) S W B E (etaStar N))
    rw [tendsto_pi_nhds]
    intro ω
    have he : evalMatrix p (X ω) = diagU (H ω).eigenvectorUnitary (H ω).eigenvalues :=
      (H ω).spectral_theorem
    have h := windowLimit (H ω).eigenvalues (H ω).eigenvectorUnitary
      (unitary.coe_star_mul_self _) (unitary.coe_mul_star_self _) (S.schurLift (X ω)) B E _ hη
    rw [← he] at h
    exact h
  have he : actualError S hp W E Q N =
      fun ω => ∑ a, ∑ b, f (regularCoordinate Q 0 a b) ω := by
    funext ω
    exact windowError_eq_sum (fun i => (H ω).eigenvalues i - E) (etaStar N)
      (S.overlapEigenvectors hp (X ω) (hX ω)) Q 0 (S.schurLift_overlap_first_block (X ω)
      (H ω).eigenvectorUnitary (unitary.coe_star_mul_self _))
  rw [he]
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => hf _

#print axioms actualError_measurable
end PolynomialWigner.Paper45
