import PolynomialWigner_Paper.StarEstimate

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

def topInverse (W : WignerInput k β Ω μ) (P : Pencil k d) (E : ℝ) (N : ℕ) (ω : Ω) :=
  (P.evaluate (upper E (etaStar N)) (fun i => W.X N i ω))⁻¹

def positiveTrace (W : WignerInput k β Ω μ) (P : Pencil k d) (E : ℝ) (N : ℕ)
    (A : InternalMatrix d) (ω : Ω) :=
  let G := topInverse W P E N ω
  let B := fullPhysicalLift (n:=Fin N) A
  (trace (hermitianImag G*B*hermitianImag G*Bᴴ)).re / (N:ℝ)

theorem starSigned (W : WignerInput k β Ω μ) (P : Pencil k d) (E : ℝ) (hn : 0 < N)
    (A : InternalMatrix d) (st : Bool × Bool) :
    (fun ω => signedTwoTrace (topInverse W P E N ω) (fullPhysicalLift A) st) =
      fun ω => (N:ℂ) * pairValue W P N (starArg E N st.1) (starArg E N st.2) A Aᴴ ω := by
  funext ω
  let X := fun i => W.X N i ω
  have h (s : Bool) : (P.evaluate (starArg E N s) X)⁻¹ =
      if s then topInverse W P E N ω else (topInverse W P E N ω)ᴴ := by
    cases s
    · rw [starArg,if_neg (by decide),P.evaluate_adjoint X (W.hermitian N · ω),
        ← Matrix.conjTranspose_nonsing_inv]
      rfl
    · rfl
  rw [pairValue,← fullPairTrace,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne' : (N:ℂ) ≠ 0),
    h,h,← fullPhysicalLift_conjTranspose]
  rfl

theorem starIntegrable [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hn : 0 < N) (A : InternalMatrix (Fintype.card κ))
    (st : Bool × Bool) :
    Integrable (fun ω => signedTwoTrace (topInverse W P E N ω) (fullPhysicalLift A) st) μ := by
  have hh : etaStar N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn) (by norm_num)
  have a := starPair (E:=E) one_pos hn hh st.1 st.2
  rw [starSigned W P E hn A st]
  exact (pairValueInt W S hp hn (heightScale hn (by norm_num : (0:ℝ)≤2/5) a.2.2.2.2.1)
    a.band.small₁ a.band.small₂ A Aᴴ).const_mul _

theorem combineSigns {Z : ℝ} {a b c d : ℂ} (ha : ‖a‖ ≤ Z) (hb : ‖b‖ ≤ Z)
    (hc : ‖c‖ ≤ Z) (hd : ‖d‖ ≤ Z) :
    ‖(1/4:ℂ)*(a+b-c-d)‖ ≤ Z := by
  rw [norm_mul]
  norm_num
  linarith [norm_sub_le (a+b-c) d,norm_sub_le (a+b) c,norm_add_le a b]

theorem positiveEstimate (W : WignerInput k β Ω μ) (P : Pencil k d) (E : ℝ) (hn : 0 < N)
    (A : InternalMatrix d)
    (hi : ∀ st, Integrable (fun ω => signedTwoTrace (topInverse W P E N ω) (fullPhysicalLift A) st) μ) :
    Integrable (positiveTrace W P E N A) μ ∧
    ∀ u, StarMean W P E N A u → (∫ ω, positiveTrace W P E N A ω ∂μ) ≤ u := by
  let G := topInverse W P E N
  let B := fullPhysicalLift (n:=Fin N) A
  let f := fun ω => trace (hermitianImag (G ω)*B*hermitianImag (G ω)*Bᴴ)
  have hf : Integrable f μ := by
    have he : f = fun ω => (1/4 : ℂ) * (signedTwoTrace (G ω) B (true,false) +
        signedTwoTrace (G ω) B (false,true) - signedTwoTrace (G ω) B (true,true) -
        signedTwoTrace (G ω) B (false,false)) := by
      funext ω
      exact imaginary_four_sign_trace _ _ _ _ rfl
    rw [he]
    exact ((((hi (true,false)).add (hi (false,true))).sub (hi (true,true))).sub
      (hi (false,false))).const_mul _
  refine ⟨hf.re.div_const _,?_⟩
  intro u hu
  have hs (st : Bool × Bool) : ‖∫ ω, signedTwoTrace (G ω) B st ∂μ‖ ≤ (N:ℝ)*u := by
    unfold G B
    rw [starSigned W P E hn A st,integral_const_mul,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hu _ _) (Nat.cast_nonneg _)
  have h0 : ‖∫ ω, f ω ∂μ‖ ≤ (N:ℝ)*u := by
    unfold f
    rw [expected_four_signs G B hi]
    exact combineSigns (hs _) (hs _) (hs _) (hs _)
  change (∫ ω, RCLike.re (f ω) / (N:ℝ) ∂μ) ≤ u
  rw [integral_div,integral_re hf,div_le_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm]
  exact (Complex.re_le_norm _).trans h0

#print axioms positiveEstimate
end PolynomialWigner.Paper45
