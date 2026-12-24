import PolynomialWigner_Paper.SmoothTest
import PolynomialWigner_Paper.SumResidual
import PolynomialWigner.GlobalJetMeasurability

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {d N k : ℕ} (P : Pencil k d) (z w : ℂ)
set_option maxHeartbeats 1100000

def orders (q : ℕ × ℕ) := List.replicate q.1 false ++ List.replicate q.2 true

theorem ordersLength (q : ℕ × ℕ) : (orders q).length = q.1 + q.2 := by simp [orders]

def input (x : Config k N) := pencils P z w (hermitianMatricesFromEntries x)

variable {p : NCPolynomial k} (hp : P.Realizes p) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
include hp hz hw in
theorem inputValid (x : Config k N) : Valid (input P z w x) := by
  intro s
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  exact (hp N _ (if s then w else z) (hermitianMatricesFromEntries_hermitian x)
    (by split <;> assumption)).1

def mixed (f : Coord k N → PairMatrix d N → ℂ) : Family k N :=
  fun v q x => along (P.actualHermitianDirections v.1) (f v) (orders q) (input P z w x)

theorem atShift {g : PairMatrix d N → ℂ} {L : PairMatrix d N}
    (hg : SmoothPair ℝ g) (hL : Valid L) (U : PairMatrix d N)
    (s : Bool) (l : List Bool) (x : ℝ) :
    HasDerivAt (fun t => along U g l (shifted L (U s) (t-x))) (along U g (s::l) L) x := by
  have hd : HasDerivAt (fun t => along U g l (shifted L (U s) t)) (along U g (s::l) L) (x-x) := by
    rw [sub_self]; exact alongD hg U l L hL s
  simpa only [Function.comp_def,one_smul] using hd.scomp (h:=fun u => u-x) x ((hasDerivAt_id' x).sub_const x)

include hp hz hw in
theorem genuineMixed (f : Coord k N → PairMatrix d N → ℂ)
    (hf : ∀ v, SmoothPair ℝ (f v)) : Genuine (mixed P z w f) := by
  have hv := inputValid (N:=N) P z w hp hz hw
  constructor
  · intro v q
    have hc : Continuous (input (N:=N) P z w) :=
      continuous_pi fun s => P.continuous_evaluate_hermitian (if s then w else z)
    exact (smoothAlong (hf v) _ (orders q)).continuousOn.comp_continuous hc hv
  intro v y
  let U := P.actualHermitianDirections v.1
  let T := fun x t : ℝ => input P z w (replaceEntry v.1 (⟨x,t⟩:ℂ) y)
  let J := fun q x t => along U (f v) (orders q) (T x t)
  have hx (q : ℕ × ℕ) (x t : ℝ) : HasDerivAt (fun u => J q u t) (J (q.1+1,q.2) x t) x := by
    have he (u : ℝ) : T u t = shifted (T x t) (U false) (u-x) := by
      funext s
      dsimp only [T,input,pencils,shifted]
      rw [P.evaluate_hermitianReplaceEntry, P.evaluate_hermitianReplaceEntry _ _ (⟨x,t⟩:ℂ)]
      simp only [U,
        Pencil.actualHermitianDirections,Bool.false_eq_true,if_false,sub_smul]
      abel
    simp only [J,orders,List.replicate_succ,List.cons_append]
    apply (atShift (hf v) (hv _) U false (orders q) x).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun u => congrArg (along U (f v) (orders q)) (he u)
  have ht (q : ℕ × ℕ) (x t : ℝ) : HasDerivAt (fun u => J q x u) (J (q.1,q.2+1) x t) t := by
    have he (u : ℝ) : T x u = shifted (T x t) (U true) (u-t) := by
      funext s
      dsimp only [T,input,pencils,shifted]
      rw [P.evaluate_hermitianReplaceEntry, P.evaluate_hermitianReplaceEntry _ _ (⟨x,t⟩:ℂ)]
      simp only [U,
        Pencil.actualHermitianDirections,if_true,sub_smul]
      abel
    have heq : (orders (q.1,q.2+1)).Perm (true::orders q) := by
      simp only [orders,List.replicate_succ]
      exact List.perm_middle
    unfold J
    rw [alongPerm (hf v) U heq (T x t) (hv _)]
    apply (atShift (hf v) (hv _) U true (orders q) t).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun u => congrArg (along U (f v) (orders q)) (he u)
  exact ⟨⟨J,hx,ht⟩,fun _ _ => rfl⟩

def tests (A B : InternalMatrix d) (m n : ℕ) : Family k N :=
  mixed P z w fun v => productTest P z A B (physicalEntryDirection P.K v.1 v.2) m n

include hp hz hw in
theorem genuineTests (A B : InternalMatrix d) (m n : ℕ) :
    Genuine (tests (N:=N) P z w A B m n) :=
  genuineMixed P z w hp hz hw _ (fun _ => smoothProduct P z A B _ m n)

#print axioms genuineTests
end PolynomialWigner.Paper45
