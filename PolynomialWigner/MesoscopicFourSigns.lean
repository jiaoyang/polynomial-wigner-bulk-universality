import PolynomialWigner.MesoscopicOverlap
import PolynomialWigner.TwoResolventBounds

/-! The original four signed two-resolvent estimates imply the positive
trace estimate used for simultaneous mesoscopic overlaps. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

/-- A fixed four-sign trace family, with the adjoint resolvent as its lower
half-plane member. -/
def signedTwoTrace {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℂ) (st : Bool × Bool) : ℂ :=
  Matrix.trace ((if st.1 then G else G.conjTranspose)*B*
    (if st.2 then G else G.conjTranspose)*B.conjTranspose)

theorem norm_positiveTrace_le_signed_sum {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℂ) :
    ‖Matrix.trace (hermitianImag G*B*hermitianImag G*B.conjTranspose)‖ ≤
      ∑ st : Bool × Bool, ‖signedTwoTrace G B st‖ := by
  have h (s t : Bool) : ‖signedTwoTrace G B (s,t)‖ ≤
      ∑ st : Bool × Bool, ‖signedTwoTrace G B st‖ :=
    Finset.single_le_sum (fun st _ => norm_nonneg (signedTwoTrace G B st)) (Finset.mem_univ (s,t))
  exact norm_imaginary_trace_le G G.conjTranspose B B.conjTranspose rfl _
    (h true false) (h false true) (h true true) (h false false)

/-- Four original weak two-resolvent estimates give the positive trace
bound. This is a union over four fixed signs, with no random labels. -/
theorem positiveTrace_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (G B : (N : ℕ) → Ω → Matrix (ι N) (ι N) ℂ)
    (htrace : ∀ st : Bool × Bool, StochasticallyDominated μ
      (fun N ω => ‖signedTwoTrace (G N ω) (B N ω) st‖/(N:ℝ)) (fun _ => 1)) :
    StochasticallyDominated μ
      (fun N ω => (Matrix.trace (hermitianImag (G N ω)*B N ω*
        hermitianImag (G N ω)*(B N ω).conjTranspose)).re/(N:ℝ)) (fun _ => 1) := by
  have hs := stochasticallyDominated_finite_sum_unit _ htrace
  apply hs.mono _ (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hpos : 0 ≤ ∑ st : Bool × Bool, ‖signedTwoTrace (G N ω) (B N ω) st‖/(N:ℝ) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) hn.le
  rw [abs_div,abs_of_pos hn,abs_of_nonneg hpos,← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (norm_positiveTrace_le_signed_sum (G N ω) (B N ω))) hn.le

end PolynomialWigner
