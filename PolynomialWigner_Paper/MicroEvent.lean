import PolynomialWigner_Paper.MicroScalar
import PolynomialWigner_Paper.RefEvent
import PolynomialWigner_Paper.EntryMicro

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

structure Micro {p : NCPolynomial k} (hp : SelfAdjointPolynomial p) (P : Pencil k d)
    (E : ℝ) (b : BoundaryData d) (T : Set ℂ) (ξ R C M L : ℝ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i) : Prop where
  pos : 0 < N
  coeff : ∀ i, ‖X i‖ ≤ R
  entry : ∀ a i j, ‖X a i j‖ ≤ (N:ℝ)^(-(1:ℝ)/2+ξ)
  reference : ‖P.resolventMean (refPoint E N) X - b.plus‖ ≤ L*tenth N
  counts : Counts (eigen hp X hX) E (floorHeight N ξ) (2*C+1)
  tails : ∀ t q : ℝ, floorHeight N ξ ≤ t → 2 ≤ q →
    (∑ i, if t < |eigen hp X hX i-E| then 1/|eigen hp X hX i-E|^q else 0) ≤
      realPowerTailConstant q*((2*C+1)*N)*t^(1-q)
  near : ∀ w ∈ T, Near E M ξ N (spectralParameter N E b.sigma w)
  full : ∀ w ∈ T,
    fullMax (P.evaluate (spectralParameter N E b.sigma w) X)⁻¹ ≤ M*C*(N:ℝ)^ξ
  blocks : ∀ w ∈ T, ∀ i j,
    ‖P.physicalResolvent (spectralParameter N E b.sigma w) X i j‖ ≤ descentCost d M C*(N:ℝ)^ξ
  average : ∀ w ∈ T,
    ‖P.resolventMean (spectralParameter N E b.sigma w) X‖ ≤ descentCost d M C*(N:ℝ)^ξ
  stieltjes : ∀ w ∈ T,
    ‖scalar (eigen hp X hX) E b w‖ ≤ scalarCost b (descentCost d M C)*(N:ℝ)^ξ
  first : ∀ w ∈ T,
    (∑ i, 1/‖(eigen hp X hX i:ℂ)-spectralParameter N E b.sigma w‖) ≤
      sumCost (2*C+1) M ξ * (N:ℝ)^(1+ξ)

variable [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : Q.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)

include hr in
theorem microEvent (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0)
    {ξ : ℝ} (hx : 0 < ξ) (hx' : ξ < 1/10) :
    ∃ R C M L : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < M ∧ 0 < L ∧
    ∃ G, HighProbability μ G ∧ ∀ N, ∀ ω ∈ G N,
      Micro hp Q E b T ξ R C M L (fun i => W.X N i ω) (W.hermitian N · ω) := by
  classical
  have hx1 : ξ < 1 := by linarith
  obtain ⟨M,hm,ha⟩ := nearCompact E (sigmaPos b) hx T ht hoff
  obtain ⟨r,R,C,hr',hR,hc,h⟩ := priorEvent S hp W E hr.1.1
  obtain ⟨G,hG,hg⟩ := h ξ hx hx1.le
  obtain ⟨H,hH,hh⟩ := entryEvent W hx
  obtain ⟨L,hl,B,hB,hb⟩ := refEvent S hp W E hr
  let Ready := fun N => floorHeight N ξ ≤ r ∧ ∀ w ∈ T,
    Near E M ξ N (spectralParameter N E b.sigma w)
  have he : ∀ᶠ N in atTop, Ready N := (floorSmall hx1 hr').and ha
  let A : ℕ → Set Ω := fun N => if Ready N then Set.univ else ∅
  have hA : HighProbability μ A := by
    refine ⟨fun N => ?_,?_⟩
    · unfold A
      split <;> simp
    intro s _
    filter_upwards [he] with N hN
    simp [A,hN]
  refine ⟨R,C,M,L,hR,hc,hm,hl,_,((hG.inter hH).inter hB).inter hA,?_⟩
  rintro N ω ⟨⟨⟨hω,hω'⟩,hω''⟩,ho⟩
  have hN : Ready N := by by_contra hN; simp [A,hN] at ho
  obtain ⟨hn,hX,hp0⟩ := hg N ω hω
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have ht0 : 0 < floorHeight N ξ := Real.rpow_pos_of_pos (by positivity) _
  have ht1 : floorHeight N ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
  let X := fun i => W.X N i ω
  have hu (x t : ℝ) (hrx : |x-E| ≤ r) (h1 : floorHeight N ξ ≤ t) (h2 : t ≤ 1) :
      Point (Q.evaluate (upper x t) X)⁻¹ t C := by
    have hz : |(upper x t).im| = t := by simp [upper,abs_of_pos (ht0.trans_le h1)]
    have h' := hp0 (upper x t) (by simpa [upper] using hrx) (h1.trans hz.ge) (hz.le.trans h2)
    rw [hz] at h'
    exact h'
  have cnt := countPoint hp (S.realizes hp) X (W.hermitian N · ω) hn ht0 hc
    (hu E · (by simpa using hr'.le))
  have hc' : 0 ≤ 2*C+1 := by linarith
  have near := hN.2
  have pt (w) (hw : w ∈ T) :=
    hu _ _ ((near w hw).real.trans hN.1) le_rfl ht1
  let F := S.polynomialSchurFamily hp
  have mb (w) (hw : w ∈ T) :=
    microBlocks F X (W.hermitian N · ω) hn (near w hw) (pt w hw)
  exact ⟨hn,hX,hh N hn ω hω',hb N hn ω hω'',cnt,
    fun _ _ h1 h2 => cnt.tail hc' (ht0.trans_le h1) h1 (by linarith),near,
    fun w hw => heightDescent F X (W.hermitian N · ω) hn (near w hw) (pt w hw),
    fun w hw => (mb w hw).1,fun w hw => (mb w hw).2,
    fun w hw => scalarBound hp (S.realizes hp) X (W.hermitian N · ω) hn (near w hw).off
      (Real.one_le_rpow hn' hx.le) (mb w hw).2,
    fun w hw => cnt.first hn hx hc' (near w hw).off (near w hw).depth (near w hw).close⟩

#print axioms microEvent
end PolynomialWigner.Paper45
