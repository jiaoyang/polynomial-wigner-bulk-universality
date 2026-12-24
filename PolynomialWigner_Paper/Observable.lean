import PolynomialWigner_Paper.Leibniz

/-! The fluctuation after elimination of W, and the entry observable P.
The final internal matrix B is C M₁ after cyclic rotation. -/
noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {d k N : ℕ} (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1300000

def fluctuation (L : PairMatrix d N) : ℂ :=
  let G := mean (singleBlock (invs L) false)
  let H := mean (singleBlock (invs L) true)
  let Y := mean (pairBlock (invs L) A)
  trace (Y * (B*P.constant z)) - trace (H * (B*A)) -
    cross P B G Y - cross P B Y H

def entryTest (D : Blocks d N) (L : PairMatrix d N) :=
  ntr (D * pairBlock (invs L) A * physicalLift B)

def pencils (w : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : PairMatrix d N :=
  fun s => P.evaluate (if s then w else z) X

theorem fluctuation_eq (w : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnit (P.evaluate z X)) :
    fluctuation P z A B (pencils P z w X) = ntr (underTwo P X z w A * physicalLift B) := by
  have hi := P.physicalBlock_resolvent_identity z X hu
  have ht := two_resolvent_random_entry_identity (N:ℂ)⁻¹ (P.constant z) A _ _
    (P.physicalResolvent w X) (P.physicalTwoResolvent z w X A) hi rfl
  let G := P.resolventMean z X
  let H := P.resolventMean w X
  let Y := mean (P.physicalTwoResolvent z w X A)
  change trace (Y * (B*P.constant z)) - trace (H * (B*A)) -
    cross P B G Y - cross P B Y H = _
  dsimp only [ntr,underTwo]
  rw [physicalBlockMean_mul_physicalLift,physicalBlockMean_sub,physicalBlockMean_sub,
    physicalBlockMean_physicalLift_mul,physicalBlockMean_physicalLift_mul,← ht]
  change _ = trace ((P.constant z * Y - A*H - P.variance G*Y - P.variance Y*H)*B)
  simp only [Matrix.sub_mul,trace_sub,Matrix.mul_assoc,cross]
  rw [trace_mul_comm (P.constant z),trace_mul_comm A,Matrix.mul_assoc,Matrix.mul_assoc]

def fluctuationJet (U : PairMatrix d N) (l : List Bool) (L : PairMatrix d N) : ℂ :=
  trace (mean (value A U .regular l L) * (B*P.constant z)) -
    trace (mean (value A U (.single true) l L) * (B*A)) -
    ((splits l).map (splitVal P A B U (.single false) .regular L)).sum -
    ((splits l).map (splitVal P A B U .regular (.single true) L)).sum

theorem fluctuationDerivative (U : PairMatrix d N) (l : List Bool)
    (L : PairMatrix d N) (h : Valid L) :
    along U (fluctuation P z A B) l L = fluctuationJet P z A B U l L := by
  apply alongOfRule _ _ _ _ _ l L h
  · intro T _
    simp only [fluctuationJet,splits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rfl
  intro T ht s u
  have h1 := traceD ((meanD (valueD T ht A U s .regular u)).mul_const (B*P.constant z))
  have h2 := traceD ((meanD (valueD T ht A U s (.single true) u)).mul_const (B*A))
  have h3 := splitListD P A B U (.single false) .regular T ht s (splits u)
  have h4 := splitListD P A B U .regular (.single true) T ht s (splits u)
  exact ((h1.sub h2).sub h3).sub h4

theorem entryDerivative (D : Blocks d N) (U : PairMatrix d N) (l : List Bool)
    (L : PairMatrix d N) (h : Valid L) :
    along U (entryTest A B D) l L =
    ntr (D * value A U .regular l L * physicalLift B) := by
  let f := fun v T => ntr (D * value A U .regular v T * physicalLift B)
  apply alongOfRule _ _ f (fun _ _ => rfl) _ l L h
  intro T ht s u
  exact traceD (meanD (((valueD T ht A U s .regular u).const_mul D).mul_const (physicalLift B)))

def orderedPair (K : InternalMatrix d) (i j : Fin N) : PairMatrix d N :=
  fun s => physicalBlocks.symm (delta K i j s)

theorem orderedValue (K : InternalMatrix d) (i j : Fin N) (e : SupportedResolventWord)
    (l : List Bool) (L : PairMatrix d N) :
    value A (orderedPair K i j) e l L = jet (invs L) A e l K i j := by
  simp only [value,orderedPair,AlgEquiv.apply_symm_apply,jet]

#print axioms fluctuation_eq
#print axioms fluctuationDerivative
#print axioms entryDerivative
end PolynomialWigner.Paper45
