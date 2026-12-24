import PolynomialWigner_Paper.Runs
import PolynomialWigner_Paper.Defect
import PolynomialWigner_Paper.Covariance
import PolynomialWigner.NonregularResolventCoordinate
import PolynomialWigner_Paper.Dual

/-! Ordered insertions. The product of blocks used in the trace is indexed
by the very same links as the parity lemma. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d N k : ℕ}
set_option maxHeartbeats 1300000

def delta (K : InternalMatrix d) (i j : Fin N) (s : Bool) :=
  stdBasisMatrix (site i j s) (site i j (!s)) K

def selected (i j : Fin N) (t : Link (Blocks d N)) :=
  t.1 (site i j t.2.1) (site i j t.2.2)

def cycleMatrix (K : InternalMatrix d) (i j : Fin N) (c : Cycle (Blocks d N)) :=
  delta K i j c.start * (c.rest.map (fun a => a.1 * delta K i j a.2)).prod * c.last

def cutProduct (K : InternalMatrix d) (i j : Fin N) (l : List (Link (Blocks d N))) :=
  (l.map (fun t => K * selected i j t)).prod

theorem cutAux (K : InternalMatrix d) (i j : Fin N) (a b : Bool) (Z : Blocks d N)
    (l : List (Blocks d N × Bool)) (L : InternalMatrix d) :
    trace (stdBasisMatrix (site i j a) (site i j (!b)) (L*K) *
      (l.map (fun t => t.1 * delta K i j t.2)).prod * Z) =
    L * cutProduct K i j (linksFrom a b Z l) := by
  induction l generalizing L b with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.mul_one,trace_coordinate_mul,linksFrom,
      cutProduct,List.map_cons,selected, List.prod_cons,Matrix.mul_assoc]
  | cons t l ih =>
    rcases t with ⟨B,x⟩
    rw [List.map_cons,List.prod_cons,← Matrix.mul_assoc,← Matrix.mul_assoc]
    unfold delta
    rw [Matrix.StdBasisMatrix.stdBasisMatrix_mul_mul_stdBasisMatrix]
    have he := ih x (L*K*B (site i j (!b)) (site i j x))
    unfold delta at he
    rw [he]
    simp only [cutProduct,linksFrom,List.map_cons,List.prod_cons,selected,Matrix.mul_assoc]

theorem cycleMean (K : InternalMatrix d) (i j : Fin N) (c : Cycle (Blocks d N)) :
    mean (cycleMatrix K i j c) = (N:ℂ)⁻¹ • cutProduct K i j c.links := by
  have h := cutAux K i j c.start c.start c.last c.rest 1
  rw [Matrix.one_mul,Matrix.one_mul] at h
  exact congrArg ((N:ℂ)⁻¹ • ·) h

theorem cycleTrace (K : InternalMatrix d) (i j : Fin N) (c : Cycle (Blocks d N)) :
    ntr (cycleMatrix K i j c) = (N:ℂ)⁻¹ * trace (cutProduct K i j c.links) := by
  change trace (mean _) = _
  rw [cycleMean,trace_smul,smul_eq_mul]

theorem ntr_comm (A B : Blocks d N) : ntr (A*B) = ntr (B*A) :=
  trace_physicalBlockMean_mul_comm _ A B

def Run.prefix (G : Bool → Blocks d N) (Y : Blocks d N) (e : Run) :=
  e.rest.map (fun a => (atom G Y a.1,a.2))

def Run.mark (G : Bool → Blocks d N) (Y : Blocks d N) (B : InternalMatrix d) (s : Bool)
    (e : Run) : Cycle (Blocks d N) :=
  ⟨s,e.prefix G Y,atom G Y e.last * physicalLift B⟩

theorem markEq (G : Bool → Blocks d N) (Y : Blocks d N) (K B : InternalMatrix d)
    (i j : Fin N) (s : Bool) (e : Run) :
    delta K i j s * runVal G Y (delta K i j) e * physicalLift B =
      cycleMatrix K i j (e.mark G Y B s) := by
  simp only [cycleMatrix,Run.mark,Run.prefix,List.map_map,Function.comp_def,
    runVal,Matrix.mul_assoc]

def wrap (G : Bool → Blocks d N) (Y : Blocks d N) (B : InternalMatrix d)
    (a : Atom) (s : Bool) (e : Run) : Cycle (Blocks d N) :=
  ⟨s,e.prefix G Y,atom G Y e.last * physicalLift B * atom G Y a⟩

theorem wrapEq (G : Bool → Blocks d N) (Y : Blocks d N) (K B : InternalMatrix d)
    (i j : Fin N) (s : Bool) (a : Atom) (e : Run) :
    ntr (runVal G Y (delta K i j) ⟨(a,s)::e.rest,e.last⟩ * physicalLift B) =
      ntr (cycleMatrix K i j (wrap G Y B a s e)) := by
  simp only [runVal,List.map_cons,List.prod_cons,Matrix.mul_assoc]
  rw [ntr_comm (atom G Y a)]
  simp only [cycleMatrix,wrap,Run.prefix,List.map_map,Function.comp_def,Matrix.mul_assoc]

#print axioms cycleTrace
#print axioms wrapEq
end PolynomialWigner.Paper45
