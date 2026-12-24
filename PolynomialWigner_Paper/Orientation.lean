import PolynomialWigner_Paper.SmoothTest
import PolynomialWigner_Paper.Covariance

noncomputable section
open Matrix Filter
namespace PolynomialWigner.Paper45
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {d N k : ℕ}
set_option maxHeartbeats 900000

abbrev Coeff := Bool → Bool → ℂ

def coeff (a : EntryIndex k N) : Coeff := fun s b =>
  if a.2.1.1 = a.2.1.2 then (if s || b then 0 else 1)
  else if s then (if b then -Complex.I else Complex.I) else 1

theorem coeffNorm (a : EntryIndex k N) (s b : Bool) : ‖coeff a s b‖ ≤ 1 := by
  unfold coeff
  split_ifs <;> simp

def Combines (c : Coeff) (U V : PairMatrix d N) :=
  ∀ s, U s = c s false • V false + c s true • V true

theorem directionComponents (P : Pencil k d) (a : EntryIndex k N) (s : Bool) :
    physicalEntryDirection P.K a s =
      coeff a s false • delta (P.K a.1) a.2.1.1 a.2.1.2 false +
      coeff a s true • delta (P.K a.1) a.2.1.1 a.2.1.2 true := by
  rw [← P.physicalBlocks_actualHermitianDirections,directions]
  cases s <;> by_cases h : a.2.1.1 = a.2.1.2 <;>
    simp [coeff,delta,site,h,ordered,smul_sub,sub_eq_add_neg]

theorem combinesActual (P : Pencil k d) (a : EntryIndex k N) :
    Combines (coeff a) (P.actualHermitianDirections a)
      (orderedPair (P.K a.1) a.2.1.1 a.2.1.2) := by
  intro s
  apply physicalBlocks.injective
  simp only [P.physicalBlocks_actualHermitianDirections,directionComponents,
    map_add,map_smul,orderedPair,AlgEquiv.apply_symm_apply]

def blend (c : Coeff) : List Bool → (List Bool → ℂ) → ℂ
  | [], φ => φ []
  | s::l, φ => blend c l (fun u => c s false * φ (false::u) + c s true * φ (true::u))

theorem blendD (c : Coeff) (l : List Bool) (g : List Bool → ℝ → ℂ) (g' : List Bool → ℂ)
    (hg : ∀ u, HasDerivAt (g u) (g' u) 0) :
    HasDerivAt (fun t => blend c l (fun u => g u t)) (blend c l g') 0 := by
  induction l generalizing g g' with
  | nil => exact hg []
  | cons s l ih =>
    exact ih (fun u t => c s false * g (false::u) t + c s true * g (true::u) t) _
      (fun u => ((hg _).const_mul _).add ((hg _).const_mul _))

theorem alongComponents {U V : PairMatrix d N} {c : Coeff} (hc : Combines c U V)
    {f : PairMatrix d N → ℂ} (hf : SmoothPair ℂ f)
    (l : List Bool) (L : PairMatrix d N) (hL : Valid L) :
    along U f l L = blend c l (fun u => along V f u L) := by
  induction l generalizing L with
  | nil => rfl
  | cons s l ih =>
    rw [along,blend]
    apply HasDerivAt.deriv
    have hd (u : List Bool) : HasDerivAt (fun t => along V f u (shifted L (U s) t))
        (c s false * along V f (false::u) L + c s true * along V f (true::u) L) 0 := by
      have hg := smoothAlong hf V u
      have ht : tangent (U s) =
          c s false • tangent (V false) + c s true • tangent (V true) := by
        funext b
        simp [tangent,hc s,add_comm]
      rw [along,along,(stepDerivative hg L hL (V false)).deriv,
        (stepDerivative hg L hL (V true)).deriv]
      have hd := stepDerivative hg L hL (U s)
      rw [ht,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hd
      exact hd
    apply (blendD c l (fun u t => along V f u (shifted L (U s) t)) _ hd).congr_of_eventuallyEq
    filter_upwards [validNear L hL (U s)] with t ht using ih _ ht

def orientations : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (orientations n).map (false :: ·) ++ (orientations n).map (true :: ·)

theorem orientationsLength (n : ℕ) :
    (orientations n).length = 2^n ∧ ∀ u ∈ orientations n, u.length = n := by
  induction n with
  | zero => simp [orientations]
  | succ n ih =>
    constructor
    · simp [orientations,ih.1,pow_succ]; omega
    intro u hu
    simp only [orientations,List.mem_append,List.mem_map] at hu
    rcases hu with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> simp [ih.2 _ hv]

theorem blendBound (a : EntryIndex k N) (l : List Bool) (φ : List Bool → ℂ) :
    ‖blend (coeff a) l φ‖ ≤ ((orientations l.length).map (fun u => ‖φ u‖)).sum := by
  induction l generalizing φ with
  | nil => simp [blend,orientations]
  | cons s l ih =>
    rw [blend]
    apply (ih _).trans
    rw [List.length_cons,orientations,List.map_append,List.sum_append,List.map_map,List.map_map,
      ← List.sum_map_add]
    apply List.sum_le_sum
    intro u _
    apply (norm_add_le _ _).trans
    apply add_le_add <;> rw [norm_mul] <;>
      exact mul_le_of_le_one_left (norm_nonneg _) (coeffNorm _ _ _)

#print axioms alongComponents
end PolynomialWigner.Paper45
