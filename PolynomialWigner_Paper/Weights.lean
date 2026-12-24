import PolynomialWigner_Paper.WeightedCuts

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d : ℕ} {η C w : ℝ} (R : Bool → Full d N) (A : InternalMatrix d)
set_option maxHeartbeats 1200000

def singleBlock (s : Bool) : Blocks d N := physicalBlocks (R s)
def pairBlock : Blocks d N := singleBlock R false * physicalLift A * singleBlock R true

theorem singleLeg (h : ∀ s, Point (R s) η C) (s : Bool) :
    Leg η C (singleBlock R s) 1 := .pure (.single (h s))

theorem pairLeg (h : ∀ s, Point (R s) η C) (s t : Bool) :
    Leg η C (singleBlock R s * physicalLift A * singleBlock R t) (‖A‖/η) := by
  simpa only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,singleBlock] using
    Leg.pure (Chain.pair (h s) (h t) A)

theorem tripleLeg (h : ∀ s, Point (R s) η C) (s t u : Bool) (B : InternalMatrix d) :
    Leg η C (singleBlock R s * physicalLift A * singleBlock R t * physicalLift B * singleBlock R u)
      (‖A‖*‖B‖/η^2) := by
  simpa only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,singleBlock] using
    Leg.pure (Chain.triple (h s) (h t) (h u) A B)

theorem atomLeg (h : ∀ s, Point (R s) η C) (a : Atom) :
    Leg η C (atom (singleBlock R) (pairBlock R A) a) ((‖A‖/η)^long a) := by
  cases a with
  | none => rw [long,pow_one]; exact pairLeg R A h false true
  | some s => rw [long,pow_zero]; exact singleLeg R h s

theorem atomRight (h : ∀ s, Point (R s) η C) (a : Atom) (B : InternalMatrix d) :
    Leg η C (atom (singleBlock R) (pairBlock R A) a * physicalLift B)
      ((‖A‖/η)^long a * ‖B‖) := by
  cases a with
  | none =>
    simpa only [long,pow_one,atom,pairBlock,singleBlock,map_mul,fullPhysicalLift,
      AlgEquiv.apply_symm_apply] using Leg.right (Chain.pair (h false) (h true) A) B
  | some s => rw [long,pow_zero]; exact Leg.right (Chain.single (h s)) B

theorem atomBridge (h : ∀ s, Point (R s) η C) (a b : Atom) (B : InternalMatrix d)
    (hdeg : long a + long b ≤ 1) :
    Leg η C (atom (singleBlock R) (pairBlock R A) a * physicalLift B *
      atom (singleBlock R) (pairBlock R A) b)
      ((‖A‖/η)^(long a+long b) * ‖B‖ / η) := by
  cases a with
  | none =>
    cases b with
    | none => simp [long] at hdeg
    | some t =>
      convert tripleLeg R A h false true t B using 1
      simp only [long,add_zero,pow_one]; ring
  | some s =>
    cases b with
    | none =>
      simp only [atom,pairBlock,← Matrix.mul_assoc,long,zero_add,pow_one]
      convert tripleLeg R B h s false true A using 1
      ring
    | some t => simp only [long,zero_add,pow_zero,one_mul]; exact pairLeg R B h s t

theorem prefixWeight (h : ∀ s, Point (R s) η C) (a b : Bool) (z : Blocks d N)
    (hz : Leg η C z w) (l : List (Atom × Bool)) :
    Weights η C (linksFrom a b z (l.map fun t => (atom (singleBlock R) (pairBlock R A) t.1,t.2)))
      ((‖A‖/η)^(l.map (fun t => long t.1)).sum * w) := by
  induction l generalizing b with
  | nil =>
    simp only [List.map_nil,List.sum_nil,pow_zero,one_mul,linksFrom]
    simpa only [mul_one] using Weights.cons (a:=(z,!b,a)) hz Weights.nil
  | cons t l ih =>
    rcases t with ⟨x,s⟩
    rw [List.map_cons,linksFrom,List.map_cons,List.sum_cons,pow_add,mul_assoc]
    exact .cons (atomLeg R A h x) (ih s)

theorem markWeight (h : ∀ s, Point (R s) η C) (e : Run) (B : InternalMatrix d) (s : Bool) :
    Weights η C (e.mark (singleBlock R) (pairBlock R A) B s).links
      ((‖A‖/η)^e.degree * ‖B‖) := by
  rw [Run.degree,pow_add,mul_assoc]
  exact prefixWeight R A h s s _ (atomRight R A h e.last B) e.rest

theorem wrapWeight (h : ∀ s, Point (R s) η C) (e : Run) (B : InternalMatrix d)
    (s : Bool) (a : Atom) (hd : e.degree + long a ≤ 1) :
    Weights η C (wrap (singleBlock R) (pairBlock R A) B a s e).links
      ((‖A‖/η)^(e.degree + long a) * ‖B‖ / η) := by
  unfold Run.degree at hd ⊢
  rw [Nat.add_assoc,pow_add,mul_assoc,mul_div_assoc]
  exact prefixWeight R A h s s _ (atomBridge R A h e.last a B (by omega)) e.rest

#print axioms markWeight
#print axioms wrapWeight
end PolynomialWigner.Paper45
