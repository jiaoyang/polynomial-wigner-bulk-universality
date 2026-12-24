import PolynomialWigner.AdjointTraceFamily
import PolynomialWigner.ActualRegularMeanBound

/-! The canonical finite regular family closes the actual moment system. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

abbrev RegularMatrixIndex (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev CanonicalRegularIndex (d : ℕ) :=
  (Bool × Bool) × ((RegularMatrixIndex d × Bool) × (RegularMatrixIndex d × Bool))

def regularCoordinateFamily {d : ℕ} (b : BoundaryData d) (i : RegularMatrixIndex d) : InternalMatrix d :=
  regularCoordinate b.P 0 i.1 i.2

def canonicalRegularFamily {d : ℕ} (b : BoundaryData d) (E η : ℝ) (hη : 0<η)
    (i : CanonicalRegularIndex d) : TwoResolventTraceData d :=
  schurTraceFamily (adjointClosedMatrices (regularCoordinateFamily b)) E η hη i

def canonicalRegularFinFamily {d : ℕ} (b : BoundaryData d) (E η : ℝ) (hη : 0<η)
    (i : Fin (Fintype.card (CanonicalRegularIndex d))) : TwoResolventTraceData d :=
  canonicalRegularFamily b E η hη ((Fintype.equivFin (CanonicalRegularIndex d)).symm i)

theorem regularTraceSize_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (t : κ → ℂ) : regularTraceSize (fun i => t (e i)) = regularTraceSize t := by
  unfold regularTraceSize
  rw [e.sum_comp (fun i => ‖t i‖^2)]

theorem canonicalRegularFinFamily_energy {k d N : ℕ} (P : Pencil k d) (b : BoundaryData d)
    (E η : ℝ) (hη : 0<η) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    regularTraceSize (fun i => (canonicalRegularFinFamily b E η hη i).matrixValue P X) =
      regularTraceSize (fun i => (canonicalRegularFamily b E η hη i).matrixValue P X) :=
  regularTraceSize_equiv (Fintype.equivFin (CanonicalRegularIndex d)).symm
    (fun i : CanonicalRegularIndex d => (canonicalRegularFamily b E η hη i).matrixValue P X)

theorem regularCoordinateFamily_regular {d : ℕ} (b : BoundaryData d) (i : RegularMatrixIndex d) :
    Matrix.trace (b.P*regularCoordinateFamily b i)=0 := by
  apply regularCoordinate_regular
  intro h
  have hpos := b.sigma_pos
  rw [h,Complex.zero_re] at hpos
  exact (lt_irrefl 0) hpos

theorem canonicalRegularFamily_regular {d : ℕ} (b : BoundaryData d)
    (E η : ℝ) (hη : 0<η) (i : CanonicalRegularIndex d) :
    Matrix.trace (b.P*(canonicalRegularFamily b E η hη i).Ba)=0 ∧
    Matrix.trace (b.P*(canonicalRegularFamily b E η hη i).Bb)=0 :=
  schurTraceFamily_regular b.P b.hermitianP (regularCoordinateFamily b)
    (regularCoordinateFamily_regular b) E η hη i

theorem schurSignedParameter_eq_signedSpectralPoint (E η : ℝ) (s : Bool) :
    schurSignedParameter E η s=signedSpectralPoint E η (!s) := by
  cases s <;> simp [schurSignedParameter,signedSpectralPoint,sub_eq_add_neg]

/-- Every regular output coordinate is one of the actual traces used to
measure the energy; there is no separate regular-coordinate estimate. -/
theorem canonicalRegularFamily_coordinate_bound {k d N : ℕ} (P : Pencil k d)
    (b : BoundaryData d) (E η : ℝ) (hη : 0<η)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (a : RegularMatrixIndex d × Bool)
    (s t : Bool) (i j : Fin (d+1)) :
    ‖Matrix.trace (regularCoordinate b.P 0 i j*physicalBlockMean (N:ℂ)⁻¹
      (P.physicalTwoResolvent (schurSignedParameter E η s) (schurSignedParameter E η t) X
        (adjointClosedMatrices (regularCoordinateFamily b) a)))‖ ≤
      regularTraceSize (fun v => (canonicalRegularFamily b E η hη v).matrixValue P X) := by
  have hh := norm_le_regularTraceSize
    (fun v => (canonicalRegularFamily b E η hη v).matrixValue P X) ((s,t),(a,((i,j),true)))
  simpa only [canonicalRegularFamily,schurTraceFamily,TwoResolventTraceData.matrixValue,
    adjointClosedMatrices,ite_true,Matrix.conjTranspose_conjTranspose,regularCoordinateFamily] using hh

/-- The original averaged one-resolvent error controls the full mean of
every word in the canonical family, with constants chosen before N. -/
theorem canonicalRegularFamily_mean_bound {k d : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b) (hHol : UpperHolomorphic D) :
    ∃ η₀ C B₀ B₁ : ℝ, 0<η₀ ∧ 0<C ∧ 0≤B₀ ∧ 0≤B₁ ∧
      ∀ N : ℕ, 0<N → ∀ X : Fin k → Matrix (Fin N) (Fin N) ℂ,
      (∀ r,(X r).conjTranspose=X r) → ∀ η Δ : ℝ, ∀ hη : 0<η,
      η<η₀ → 0≤Δ →
      (∀ w : ℂ, ‖w-(E:ℂ)‖<2*η → η/2≤|w.im| →
        ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w X)-D.M w‖ ≤
          Δ/((N:ℝ)*|w.im|)) →
      ∀ i : CanonicalRegularIndex d,
      ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalTwoResolvent
        (canonicalRegularFamily b E η hη i).zs (canonicalRegularFamily b E η hη i).zt X
        (canonicalRegularFamily b E η hη i).Ba)‖ ≤
      ((d+1:ℕ):ℝ)*(regularTraceSize (fun v => (canonicalRegularFamily b E η hη v).matrixValue P X)+
        (B₀+B₁*Δ/((N:ℝ)*η^2))) := by
  classical
  let B := adjointClosedMatrices (regularCoordinateFamily b)
  have hreg (i : RegularMatrixIndex d × Bool) : Matrix.trace (b.P*B i)=0 :=
    adjointClosedMatrices_regular b.P b.hermitianP _ (regularCoordinateFamily_regular b) i
  choose r c hr hc hbound using fun i => actual_regular_mean_bound P p hP D E b hR hHol (B i) (hreg i)
  let r₀ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (RegularMatrixIndex d × Bool)).Nonempty) r
  let C := 1+∑ i, c i
  let L := 1+∑ i, ((d+1:ℕ):ℝ)*‖B i‖
  let a := ‖b.P‖/‖b.P 0 0‖
  have ha : 0≤a := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC : 0<C := by
    have hh : 0≤∑ i,c i := Finset.sum_nonneg (fun i _ => (hc i).le)
    dsimp [C]; linarith
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨r₀,C,a*C,4*a*L,?_,hC,mul_nonneg ha hC.le,by positivity,?_⟩
  · exact (Finset.lt_inf'_iff _).mpr (fun i _ => hr i)
  · intro N hN X hX η Δ hη hsmall hΔ herr i
    let Z := regularTraceSize (fun v => (canonicalRegularFamily b E η hη v).matrixValue P X)
    have hci : c i.2.1 ≤ C := by
      have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => (hc j).le) (Finset.mem_univ i.2.1)
      dsimp [C]; linarith
    have hLi : ((d+1:ℕ):ℝ)*‖B i.2.1‖ ≤ L := by
      have hh := Finset.single_le_sum (fun j (_ : j∈Finset.univ) =>
        mul_nonneg (Nat.cast_nonneg (d+1)) (norm_nonneg (B j))) (Finset.mem_univ i.2.1)
      dsimp [L]; linarith
    have hscalar (w : ℂ) (hw : ‖w-(E:ℂ)‖<2*η) (hi : η/2≤|w.im|) :
        ‖Matrix.trace (B i.2.1*(physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w X)-D.M w))‖ ≤
          (L*Δ)/((N:ℝ)*|w.im|) := by
      apply (norm_trace_internal_mul_le _ _).trans
      calc
        _ ≤ L*(Δ/((N:ℝ)*|w.im|)) := mul_le_mul hLi (herr w hw hi)
          (norm_nonneg _) hL
        _ = _ := by ring
    have hh := hbound i.2.1 N hN X hX η (L*Δ) Z hη
      (hsmall.trans_le (Finset.inf'_le _ (Finset.mem_univ i.2.1))) (mul_nonneg hL hΔ)
      (zero_le_one.trans (one_le_regularTraceSize _)) hscalar (!i.1.1) (!i.1.2)
    have hcoord : ∀ u v, ‖Matrix.trace (regularCoordinate b.P 0 u v*physicalBlockMean (N:ℂ)⁻¹
        (P.physicalTwoResolvent (signedSpectralPoint E η (!i.1.1))
          (signedSpectralPoint E η (!i.1.2)) X (B i.2.1)))‖ ≤ Z := by
      intro u v
      simpa only [schurSignedParameter_eq_signedSpectralPoint] using
        canonicalRegularFamily_coordinate_bound P b E η hη X i.2.1 i.1.1 i.1.2 u v
    have hh' := hh hcoord
    rw [←schurSignedParameter_eq_signedSpectralPoint E η i.1.1,
      ←schurSignedParameter_eq_signedSpectralPoint E η i.1.2] at hh'
    apply hh'.trans
    change ((d+1:ℕ):ℝ)*(Z+a*(c i.2.1+4*(L*Δ)/((N:ℝ)*η^2))) ≤ _
    calc
      _ ≤ ((d+1:ℕ):ℝ)*(Z+a*(C+4*(L*Δ)/((N:ℝ)*η^2))) := by gcongr
      _ = _ := by ring

end PolynomialWigner
