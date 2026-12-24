import PolynomialWigner_Paper.PairGrid

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k}
set_option maxHeartbeats 1100000

abbrev MatrixIndex (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev ReadIndex (d N : ℕ) := PairGrid N × MatrixIndex d × MatrixIndex d

def basic (i : MatrixIndex d) : InternalMatrix d := stdBasisMatrix i.1 i.2 1

theorem readCard (d : ℕ) (hn : 0 < N) :
    (Fintype.card (ReadIndex d N):ℝ) ≤ (32*((d:ℝ)+1)^4)*(N:ℝ)^30 := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h : (N:ℝ)^10+1 ≤ 2*(N:ℝ)^10 := by linarith [one_le_pow₀ (n:=10) hh]
  simp only [ReadIndex,PairGrid,MatrixIndex,Mesh,SignedMesh,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  apply le_trans _ (show 2*(N:ℝ)^10 * (2*(2*(N:ℝ)^10)*(2*(2*(N:ℝ)^10))) *
    (((d:ℝ)+1)*(d+1)*((d+1)*(d+1))) = _ by ring).le
  gcongr

variable (W : WignerInput k β Ω μ)

def readValue (T : Pencil k d) (E r γ : ℝ) (N : ℕ) (i : ReadIndex d N) (ω : Ω) :=
  let z := (meshPair E r γ i.1).1
  let w := (meshPair E r γ i.1).2
  ‖Yobs W T N z w (basic i.2.1) (basic i.2.2) ω‖ / psi N (height z w)

theorem psiPos (hn : 0 < N) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    0 < psi N (height z w) := by
  have he : 0 < height z w := lt_min (abs_pos.mpr hz) (abs_pos.mpr hw)
  unfold psi
  positivity

theorem scaledMoment {F : Ω → ℂ} {x K : ℝ} (hx : 0 < x) (j : ℕ)
    (hi : Integrable (fun ω => ‖F ω‖^(2*j)) μ)
    (h : (∫ ω, ‖F ω‖^(2*j) ∂μ) ≤ K*x^(2*j)) :
    Integrable (fun ω => |‖F ω‖/x|^(2*j)) μ ∧
    (∫ ω, |‖F ω‖/x|^(2*j) ∂μ) ≤ K := by
  simp only [abs_div,abs_norm,abs_of_pos hx,div_pow]
  rw [integral_div]
  exact ⟨hi.div_const _, (div_le_iff₀ (by positivity)).mpr h⟩

theorem gridEvent [IsProbabilityMeasure μ]
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p) (E : ℝ)
    (hr : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃ t : ℝ, 0 < t ∧ ∀ r : ℝ, 0 < r → r ≤ t → ∀ γ ε : ℝ, 0 < γ → γ ≤ 1 → 0 < ε →
    ∃ G : ℕ → Set Ω, HighProbability μ G ∧ ∀ N, 0 < N → ∀ ω ∈ G N,
      ∀ i : PairGrid N, ∀ a b : MatrixIndex (Fintype.card κ),
        let z := (meshPair E r γ i).1
        let w := (meshPair E r γ i).2
        ‖Yobs W P N z w (basic a) (basic b) ω‖ ≤ (N:ℝ)^ε * psi N (height z w) := by
  obtain ⟨t,ht,h⟩ := momentCore S hp W E hr
  refine ⟨t,ht,?_⟩
  intro r h0 hrt γ ε hg hg' hε
  let I := ReadIndex (Fintype.card κ)
  let F := readValue W P E r γ
  let B := fun N : ℕ => {ω | ∃ i : I N, (N:ℝ)^ε < |F N i ω|}
  let G := fun N => (toMeasurable μ (B N))ᶜ
  refine ⟨G,⟨fun N => (measurableSet_toMeasurable _ _).compl,?_⟩,?_⟩
  · intro D hD
    simp only [G,compl_compl,measure_toMeasurable]
    apply uniform_high_moment_event I F 30 (32*((Fintype.card κ:ℝ)+1)^4)
      (by positivity) _ _ ε D hε hD
    · filter_upwards [eventually_gt_atTop 0] with N hn using readCard _ hn
    intro j
    obtain ⟨K,hK,hh⟩ := h γ hg hg' 1 j
    refine ⟨K,hK.le,?_⟩
    filter_upwards [hh,eventually_gt_atTop 0] with N hn hN
    intro i
    have hm := meshValid (E:=E) hN h0 hg' i.1
    have hh' := hn _ _ (hm.weaken hrt le_rfl) (basic i.2.1)
      (basic i.2.2) (unitNorm _ _) (unitNorm _ _)
    exact scaledMoment (psiPos hN hm.2.2.1 hm.2.2.2.1) j hh'.1 hh'.2
  intro N hn ω hω i a b z w
  have hm := meshValid (E:=E) hn h0 hg' i
  have hh : |F N (i,a,b) ω| ≤ (N:ℝ)^ε :=
    le_of_not_gt fun ht => hω (subset_toMeasurable μ (B N) ⟨(i,a,b),ht⟩)
  exact (div_le_iff₀ (psiPos hn hm.2.2.1 hm.2.2.2.1)).mp ((le_abs_self _).trans hh)

#print axioms gridEvent
end PolynomialWigner.Paper45
