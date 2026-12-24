import PolynomialWigner_Paper.SDSize

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000


variable {n : ℕ}

include hr in
theorem sdControl (n : ℕ) (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0)
    {ξ : ℝ} (hx : 0 < ξ) (hx' : ξ < 1/10) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∃ s : ℕ, ∃ G, HighProbability μ G ∧
    ∀ᶠ N in atTop, ∀ w ∈ T, ∀ v : Fin n → ℂ, (∀ j, v j ∈ T) →
      (∀ ω, ‖diagAt P W E b N w v ω‖ ≤ A*scaledEntryEnvelope N (W.entryTuple N ω)^s) ∧
      (∀ ω, ‖sdAt P hp W E b N w v ω‖ ≤ (2*A)*scaledEntryEnvelope N (W.entryTuple N ω)^s) ∧
      (∀ ω ∈ G N, ‖diagAt P W E b N w v ω‖ ≤ D*(N:ℝ)^(ξ*((n+3:ℕ):ℝ)-1)) := by
  obtain ⟨F,hf,hsize⟩ := sdSize W P E b n T ht hoff
  obtain ⟨_,_,R,C,M,L,_,hc,hm,_,⟨G,hG,g⟩,B,hb,s,h⟩ := microBounds S hp W E hr T ht hoff hx hx'
  have := zero_le_one.trans hc
  let A := F*(1+B)^(n+3)
  refine ⟨A,F*(1+M*C)^(n+3),by unfold A; positivity,by positivity,s*(n+3),G,hG,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hN hn w hw v hv
  have hr' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hall (ω : Ω) :
      let H := A*scaledEntryEnvelope N (W.entryTuple N ω)^(s*(n+3))
      ‖rawSD P W E b N w v ω‖ ≤ H ∧ ‖diagAt P W E b N w v ω‖ ≤ H := by
    let Z := scaledEntryEnvelope N (W.entryTuple N ω)
    have hz : 1 ≤ Z := scaledEntryEnvelope_one_le hn _
    have hm' : 1 ≤ (1+B)*Z^s := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right hb) (one_le_pow₀ hz)
    have hu : SDMax P (fun i => W.X N i ω) E b T ((1+B)*Z^s) := by
      rintro u hu ⟨a,i⟩ ⟨c,j⟩
      have ha := (hN ω).2.2.2 u hu
      exact ((entry_op _ a c).trans (ha.2.1 i j)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (pow_nonneg (zero_le_one.trans hz) _))
    obtain ⟨hh,hd⟩ := hsize N hn ω _ hm' hu w hw v hv
    have he : F*((1+B)*Z^s)^(n+3) = A*Z^(s*(n+3)) := by unfold A; rw [mul_pow,pow_mul,mul_assoc]
    have h' := hd.trans (div_le_self (mul_nonneg hf (pow_nonneg (zero_le_one.trans hm') _)) hr')
    exact ⟨hh.trans_eq he,h'.trans_eq he⟩
  refine ⟨fun ω => (hall ω).2,?_,?_⟩
  · intro ω
    rw [eq_sub_of_add_eq (sdIdentity S hp W E (b:=b) hn w (hoff _ hw) v (fun j => hoff _ (hv j)) ω).symm]
    exact (norm_sub_le _ _).trans ((add_le_add (hall ω).1 (hall ω).2).trans_eq (by ring))
  intro ω hω
  have a := g N ω hω
  have ha : 1 ≤ (1+M*C)*(N:ℝ)^ξ := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (Real.one_le_rpow hr' hx.le)
  have hu : SDMax P (fun i => W.X N i ω) E b T ((1+M*C)*(N:ℝ)^ξ) := by
    rintro u hu ⟨i,l⟩ ⟨j,r⟩
    exact ((fullMaxEntry _ i j l r).trans (a.full u hu)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  apply (hsize N hn ω _ ha hu w hw v hv).2.trans_eq
  rw [Real.rpow_sub (by positivity : 0 < (N:ℝ)),Real.rpow_one,Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ)),mul_pow]
  ring

#print axioms sdControl
end PolynomialWigner.Paper45
