import PolynomialWigner_Paper.EntryLine

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {M : ℝ} {n m : ℕ} {f g : Config k N → ℂ}

/-- Depth counts algebraic operations and sums over at most M N indices.
The coefficient cap and depth are independent of the physical size. -/
inductive MicroExpr (P : Pencil k d) (M : ℝ) : ℕ → (Config k N → ℂ) → Prop
  | const (a : ℂ) (ha : ‖a‖ ≤ M) : MicroExpr P M 0 (fun _ => a)
  | entry (z : ℂ) (hz : z.im ≠ 0) (hs : |z.im| ≤ 1) (hl : 1/|z.im| ≤ M*N)
      (i j : Ix d N) : MicroExpr P M 0 (entryAtom P z i j)
  | up {n m f} (h : MicroExpr P M n f) (hle : n ≤ m) : MicroExpr P M m f
  | add {n f g} (a : MicroExpr P M n f) (b : MicroExpr P M n g) :
      MicroExpr P M (n+1) (fun x => f x + g x)
  | mul {n f g} (a : MicroExpr P M n f) (b : MicroExpr P M n g) :
      MicroExpr P M (n+1) (fun x => f x * g x)
  | conj {n f} (a : MicroExpr P M n f) : MicroExpr P M (n+1) (fun x => star (f x))
  | sum {ι : Type} [Fintype ι] {n} {F : ι → Config k N → ℂ}
      (hc : (Fintype.card ι:ℝ) ≤ M*N) (a : ∀ i, MicroExpr P M n (F i)) :
      MicroExpr P M (n+1) (fun x => ∑ i, F i x)

structure ExprCap (P : Pencil k d) (M : ℝ) : Prop where
  one : 1 ≤ M
  dim : dimC d ≤ M
  coeff : ∀ a, 2 * ‖P.K a‖ ≤ M

theorem ExprCap.direction (h : ExprCap P M) (v : Coord k N) (i j : Ix d N) :
    ‖P.actualHermitianDirections v.1 v.2 i j‖ ≤ M :=
  (P.actualHermitianDirections_entry_le v.1 v.2 i j).trans
    ((mul_le_mul_of_nonneg_left (entry_op _ _ _) (by norm_num : (0:ℝ)≤2)).trans (h.coeff _))

theorem ExprCap.card (h : ExprCap P M) : (Fintype.card (Ix d N):ℝ) ≤ M*N := by
  simp only [Ix,Fintype.card_prod,Fintype.card_fin N,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h.dim (Nat.cast_nonneg _)

theorem MicroExpr.cont {p : NCPolynomial k} (hp : P.Realizes p) (a : MicroExpr P M n f) :
    Continuous f := by
  induction a with
  | const => exact continuous_const
  | entry z hz _ _ i j =>
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (P.continuous_inverse_evaluate_hermitian p hp z hz))
  | up _ _ h => exact h
  | add _ _ h i => exact h.add i
  | mul _ _ h i => exact h.mul i
  | conj _ h => exact h.star
  | sum _ _ h => exact continuous_finset_sum _ (fun i _ => h i)

theorem exprAtomD (h : ExprCap P M) (v : Coord k N) (i j : Ix d N)
    (a : ∀ i j : Ix d N, MicroExpr P M 0 (entryAtom P z i j)) :
    MicroExpr P M 4 (fun x : Config k N => (atomG P z x * P.actualHermitianDirections v.1 v.2 * atomG P z x) i j) := by
  simp only [Matrix.mul_apply]
  apply MicroExpr.sum h.card
  intro t
  apply MicroExpr.mul
  · apply MicroExpr.sum h.card
    intro s
    exact MicroExpr.mul (a i s) (.const _ (h.direction v s t))
  · exact (a t j).up (by decide)

theorem MicroExpr.diff {p : NCPolynomial k} (hp : P.Realizes p) (h : ExprCap P M)
    (v : Coord k N) (a : MicroExpr P M n f) :
    ∃ g, MicroExpr P M (2*n+4) g ∧
      ∀ x, HasDerivAt (fun t => f (entryLine v x t)) (g x) 0 := by
  induction a with
  | const c hc =>
    exact ⟨_,(MicroExpr.const 0 (by simpa using zero_le_one.trans h.one)).up (by omega),
      fun x => hasDerivAt_const 0 c⟩
  | entry z hz hs hl i j =>
    exact ⟨_,exprAtomD h v i j (.entry z hz hs hl),fun x => atomD hp hz v x i j⟩
  | up _ hl ih =>
    obtain ⟨g,hg,hd⟩ := ih
    exact ⟨g,hg.up (by omega),hd⟩
  | @add n f g _ _ i j =>
    obtain ⟨u,hu,du⟩ := i
    obtain ⟨w,hw,dw⟩ := j
    exact ⟨_,(hu.add hw).up (by omega),fun x => (du x).add (dw x)⟩
  | @mul n f g hf hg i j =>
    obtain ⟨u,hu,du⟩ := i
    obtain ⟨w,hw,dw⟩ := j
    have ha := (hu.mul (hg.up (by omega))).add
      ((hf.up (show n ≤ 2*n+4 by omega)).mul hw)
    refine ⟨_,ha.up (by omega),?_⟩
    intro x
    simpa only [entryZero] using (du x).mul (dw x)
  | conj _ ih =>
    obtain ⟨g,hg,hd⟩ := ih
    exact ⟨_,hg.conj.up (by omega),fun x => (hd x).star⟩
  | @sum ι _ n F hc _ ih =>
    choose g hg hd using ih
    refine ⟨_,(MicroExpr.sum hc hg).up (by omega),?_⟩
    intro x
    exact HasDerivAt.sum (fun i _ => hd i x)

theorem MicroExpr.partial {p : NCPolynomial k} (hp : P.Realizes p) (h : ExprCap P M)
    (v : Coord k N) (a : MicroExpr P M n f) : MicroExpr P M (2*n+4) (entryPartial v f) := by
  obtain ⟨g,hg,hd⟩ := a.diff hp h v
  have he : entryPartial v f = g := funext fun x => (hd x).deriv
  exact he.symm ▸ hg

def derivedDepth (n : ℕ) : ℕ → ℕ
  | 0 => n
  | q+1 => 2*derivedDepth n q+4

theorem MicroExpr.iterated {p : NCPolynomial k} (hp : P.Realizes p) (h : ExprCap P M)
    (a : MicroExpr P M n f) (l : List (Coord k N)) :
    MicroExpr P M (derivedDepth n l.length) (partials l f) := by
  induction l with
  | nil => exact a
  | cons v l ih => exact ih.partial hp h v

#print axioms MicroExpr.iterated
end PolynomialWigner.Paper45
