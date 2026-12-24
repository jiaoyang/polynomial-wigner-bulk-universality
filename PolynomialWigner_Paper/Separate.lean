import PolynomialWigner_Paper.Observable

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {d k N : ℕ} (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1000000

theorem crossLeft (X Y : InternalMatrix d) :
    cross P B X Y = trace (X * P.variance (Y*B)) :=
  varianceMap_trace_symmetry P.K _ _

theorem crossRight (X Y : InternalMatrix d) :
    cross P B X Y = trace (Y * (B * P.variance X)) := by
  rw [cross,trace_mul_comm,Matrix.mul_assoc]

def longCoeff (G H : InternalMatrix d) :=
  B * P.constant z - B * P.variance G - P.variance (H * B)
def firstCoeff (Y : InternalMatrix d) := - P.variance (Y*B)
def secondCoeff (Y : InternalMatrix d) := -(B*A) - B*P.variance Y

theorem separateAlgebra (G H Y X S T : InternalMatrix d) (a b : ℂ) :
    trace (X * (B*P.constant z)) - trace (T * (B*A)) -
      (cross P B S Y + cross P B G X + a) - (cross P B X H + cross P B Y T + b) =
    (trace (X * longCoeff P z B G H) + trace (S * firstCoeff P B Y) +
      trace (T * secondCoeff P A B Y)) - (a+b) := by
  rw [crossLeft P B S Y,crossRight P B G X,crossLeft P B X H,crossRight P B Y T]
  simp only [longCoeff,firstCoeff,secondCoeff,Matrix.mul_sub,Matrix.mul_neg,trace_sub,trace_neg]
  abel

def traceJet (R : PairMatrix d N) (K : InternalMatrix d)
    (l : List Bool) (e : SupportedResolventWord) (i j : Fin N) :=
  ntr (jet R A e l K i j * physicalLift B)

def mainPart (R : PairMatrix d N) (K : InternalMatrix d) (l : List Bool) (i j : Fin N) :=
  let G := mean (singleBlock R false)
  let H := mean (singleBlock R true)
  let Y := mean (pairBlock R A)
  traceJet A (longCoeff P z B G H) R K l .regular i j +
    traceJet A (firstCoeff P B Y) R K l (.single false) i j +
    traceJet A (secondCoeff P A B Y) R K l (.single true) i j

def splitPart (L : PairMatrix d N) (K : InternalMatrix d) (l : List Bool) (i j : Fin N) :=
  let U := orderedPair K i j
  ((proper l).map (splitVal P A B U (.single false) .regular L)).sum +
  ((proper l).map (splitVal P A B U .regular (.single true) L)).sum

theorem separateJet (L : PairMatrix d N) (h : Valid L) (K : InternalMatrix d)
    (l : List Bool) (hl : 0 < l.length) (i j : Fin N) :
    along (orderedPair K i j) (fluctuation P z A B) l L =
      mainPart P z A B (invs L) K l i j - splitPart P A B L K l i j := by
  rw [fluctuationDerivative _ _ _ _ _ _ _ h,fluctuationJet,splitsSum l hl,splitsSum l hl]
  dsimp only [mainPart,traceJet,splitPart,ntr]
  simp only [physicalBlockMean_mul_physicalLift,← orderedValue]
  exact separateAlgebra P z A B _ _ _ _ _ _ _ _

#print axioms separateJet
end PolynomialWigner.Paper45
