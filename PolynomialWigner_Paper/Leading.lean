import PolynomialWigner_Paper.PowerEstimate
import PolynomialWigner_Paper.ObservableMoments
import PolynomialWigner.CumulantDysonAssembly

noncomputable section
open Matrix MeasureTheory
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
    (P : Pencil k d) (z w : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1300000

def firstOrder (s : Bool) : ℕ × ℕ := if s then (0,1) else (1,0)
def weightedEntry (F : Family k N) (v : Coord k N) (x : Config k N) :=
  (entryCoordinate v.2 (x v.1) : ℂ) * F v (0,0) x

def linearPart (F : Family k N) (x : Config k N) :=
  ∑ v : Coord k N, (weightedEntry F v x - W.entryCoordinateVariance N v * F v (firstOrder v.2) x)

def leading (m n : ℕ) (L : PairMatrix d N) :=
  correction W P A B L * powers m n (fluctuation P z A B L) + powerTerm W P z A B m n L

theorem yOriginal {p : NCPolynomial k} (hp : P.Realizes p) (hz : z.im ≠ 0) (ω : Ω) :
    Yobs W P N z w A B ω =
      project B (underTwo P (fun a => W.X N a ω) z w A) := by
  have hu : IsUnit (P.evaluate z (fun a => W.X N a ω)) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hp N _ z (W.hermitian N · ω) hz).1)
  rw [Yobs,input,W.hermitianMatricesFromEntries_entryTuple,fluctuation_eq _ _ _ _ _ _ hu]
  rfl

theorem firstTest (m n : ℕ) (x : Config k N) (hv : Valid (input P z w x)) (v : Coord k N) :
    let L := input P z w x
    let D := physicalEntryDirection P.K v.1 v.2
    tests P z w A B m n v (firstOrder v.2) x =
      entryD A B D L * powers m n (fluctuation P z A B L) + stepTerm P z A B m n L v := by
  have he : orders (firstOrder v.2) = [v.2] := by cases v.2 <;> rfl
  rw [tests,mixed,he]
  exact productFirst P z A B m n _ hv v

theorem linearPartSplit (m n : ℕ) (x : Config k N) (hv : Valid (input P z w x)) :
    let L := input P z w x
    let Y := fluctuation P z A B L
    linearPart W (tests P z w A B m n) x + powerTerm W P z A B m n L =
      ∑ v : Coord k N,
        let D := physicalEntryDirection P.K v.1 v.2
        (entryCoordinate v.2 (x v.1) : ℂ) * (entryTest A B D L * powers m n Y) -
        W.entryCoordinateVariance N v * (entryD A B D L * powers m n Y) := by
  intro L Y
  rw [linearPart,powerTerm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [firstTest _ _ _ _ _ _ _ _ hv]
  let D := physicalEntryDirection P.K v.1 v.2
  have he : tests P z w A B m n v (0,0) x = entryTest A B D L * powers m n Y := by
    change entryTest A B D L * Y^m * star Y^n = _
    rw [powers,mul_assoc]
  rw [weightedEntry,he,mul_add]
  unfold Y D L
  abel

theorem leadingIdentity {p : NCPolynomial k} (hp : P.Realizes p) (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) (m n : ℕ) (hn : 0 < N) (ω : Ω) :
    let x := W.entryTuple N ω
    let Y := Yobs W P N z w A B ω
    Y * powers m n Y = linearPart W (tests P z w A B m n) x +
      leading W P z A B m n (input P z w x) := by
  intro x Y
  let L := input P z w x
  let R := invs L
  let G := singleBlock R false
  let H := singleBlock R true
  let T := pairBlock R A
  let X := fun a => W.X N a ω
  have h := linearPartSplit W P z w A B m n x (inputValid P z w hp hz hw x)
  have hd := W.projected_entry_defect_sum P N ω (project B) G T H (powers m n Y)
  have h' : linearPart W (tests P z w A B m n) x + powerTerm W P z A B m n L =
      project B (P.physicalRandomPart X*T -
        ∑ v : Coord k N, W.entryCoordinateVariance N v •
          (physicalEntryDirection P.K v.1 v.2 *
          (G*physicalEntryDirection P.K v.1 v.2*T+T*physicalEntryDirection P.K v.1 v.2*H))) *
      powers m n Y := h.trans hd.symm
  rw [two_resolvent_coordinate_contraction,W.actual_covariance_decomposition P N hn,
    W.actual_covariance_decomposition P N hn] at h'
  have he : Y = project B (P.physicalRandomPart X*T -
      physicalLift (P.variance (mean G))*T - physicalLift (P.variance (mean T))*H) := by
    have hY := yOriginal W P z w A B (N:=N) hp hz ω
    have hL : L = pencils P z w X := by
      unfold L x input
      rw [W.hermitianMatricesFromEntries_entryTuple]
    unfold T G H R
    rw [hL]
    exact hY
  change Y * powers m n Y = _ + (correction W P A B L * powers m n Y + powerTerm W P z A B m n L)
  rw [add_comm (_ * _) (powerTerm _ _ _ _ _ _ _ _),← add_assoc,h',← add_mul,correction]
  rw [← map_add]
  congr 1
  apply he.trans
  apply congrArg (project B)
  change _ = _ + (W.actualCovarianceError P N G*T+W.actualCovarianceError P N T*H)
  simp only [Matrix.add_mul,mean,varianceMap,LinearMap.coe_mk,AddHom.coe_mk,Pencil.variance]
  abel

#print axioms leadingIdentity
end PolynomialWigner.Paper45
