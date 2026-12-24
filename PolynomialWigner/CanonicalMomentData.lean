import PolynomialWigner.CanonicalRegularFamily
import PolynomialWigner.BoundaryMomentContinuity
import PolynomialWigner.FixedMomentConstants

/-! Fixed deterministic data for the canonical actual moment system. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000

abbrev CanonicalRegularFin (d : ℕ) := Fin (Fintype.card (CanonicalRegularIndex d))
def canonicalRegularIndex (d : ℕ) (i : CanonicalRegularFin d) : CanonicalRegularIndex d :=
  (Fintype.equivFin (CanonicalRegularIndex d)).symm i
def canonicalRegularBa {d : ℕ} (b : BoundaryData d) (i : CanonicalRegularFin d) : InternalMatrix d :=
  adjointClosedMatrices (regularCoordinateFamily b) (canonicalRegularIndex d i).2.1
def canonicalRegularBb {d : ℕ} (b : BoundaryData d) (i : CanonicalRegularFin d) : InternalMatrix d :=
  (adjointClosedMatrices (regularCoordinateFamily b) (canonicalRegularIndex d i).2.2).conjTranspose

@[simp] theorem canonicalRegularFinFamily_Ba {d : ℕ} (b : BoundaryData d)
    (E η : ℝ) (hη : 0<η) (i : CanonicalRegularFin d) :
    (canonicalRegularFinFamily b E η hη i).Ba=canonicalRegularBa b i := rfl
@[simp] theorem canonicalRegularFinFamily_Bb {d : ℕ} (b : BoundaryData d)
    (E η : ℝ) (hη : 0<η) (i : CanonicalRegularFin d) :
    (canonicalRegularFinFamily b E η hη i).Bb=canonicalRegularBb b i := rfl
@[simp] theorem canonicalRegularFinFamily_zs {d : ℕ} (b : BoundaryData d)
    (E η : ℝ) (hη : 0<η) (i : CanonicalRegularFin d) :
    (canonicalRegularFinFamily b E η hη i).zs=schurSignedParameter E η (canonicalRegularIndex d i).1.1 := rfl
@[simp] theorem canonicalRegularFinFamily_zt {d : ℕ} (b : BoundaryData d)
    (E η : ℝ) (hη : 0<η) (i : CanonicalRegularFin d) :
    (canonicalRegularFinFamily b E η hη i).zt=schurSignedParameter E η (canonicalRegularIndex d i).1.2 := rfl

/-- The actual transposed solutions and all deterministic constants are
selected once, before matrix sizes, moment orders, and stochastic losses. -/
structure CanonicalMomentData {k d : ℕ} (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) where
  solve : CanonicalRegularFin d → InternalMatrix d
  K : ℝ
  CB : ℝ
  P₀ : ℝ
  Pbound : ℝ
  Bbound : ℝ
  Mbound : ℝ
  η₀ : ℝ
  CE : ℝ
  B₀ : ℝ
  B₁ : ℝ
  nonneg : 0≤K ∧ 0≤CB ∧ 0≤P₀ ∧ 0≤Pbound ∧ 0≤Bbound ∧ 0≤Mbound ∧
    0<η₀ ∧ 1≤CE ∧ 0≤B₀ ∧ 0≤B₁
  K_norm : ∀ r,‖P.K r‖≤K
  K_entries : ∀ r a c,‖P.K r a c‖≤K
  Ba_entries : ∀ i,(∑ a,∑ c,‖canonicalRegularBa b i a c‖)≤CB
  Bb_entries : ∀ i,(∑ a,∑ c,‖canonicalRegularBb b i a c‖)≤P₀
  Ba_norm : ∀ i,‖canonicalRegularBa b i‖≤Bbound
  Mt_norm : ∀ i,‖boundarySign b (canonicalRegularIndex d i).1.2‖≤Mbound
  functional_norm : ∀ i,‖internalLeftTraceFunctional
    (solve i*boundarySign b (canonicalRegularIndex d i).1.1)‖≤Pbound
  functional : ∀ N,0<N → ∀ i,∀ v : EntryIndex k N × Bool,∀ U H,
    0≤H → (∀ a c,‖U a c‖≤H) →
    ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N (internalLeftTraceFunctional
      (solve i*boundarySign b (canonicalRegularIndex d i).1.1)))
      (physicalEntryDirection P.K v.1 v.2) U‖≤P₀*H
  dyson : ∀ i,boundarySign b (canonicalRegularIndex d i).1.1*
    (P.K₀-(E:ℂ)•distinguished d-varianceMap P.K (boundarySign b (canonicalRegularIndex d i).1.1))=1
  stable : ∀ i,solve i-varianceMap P.K (boundarySign b (canonicalRegularIndex d i).1.2*
    solve i*boundarySign b (canonicalRegularIndex d i).1.1)=canonicalRegularBb b i
  boundary : ∀ η,0<η → η<η₀ → ∀ s,
    ‖D.M (schurSignedParameter E η s)-boundarySign b s‖≤CE*η
  mean : ∀ N,0<N → ∀ X : Fin k → Matrix (Fin N) (Fin N) ℂ,
    (∀ r,(X r).conjTranspose=X r) → ∀ η Δ,∀ hη : 0<η,η<η₀ → 0≤Δ →
    (∀ w:ℂ,‖w-(E:ℂ)‖<2*η → η/2≤|w.im| →
      ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w X)-D.M w‖≤Δ/((N:ℝ)*|w.im|)) →
    ∀ i,‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalTwoResolvent
      (canonicalRegularFinFamily b E η hη i).zs (canonicalRegularFinFamily b E η hη i).zt X
      (canonicalRegularFinFamily b E η hη i).Ba)‖≤
    ((d+1:ℕ):ℝ)*(regularTraceSize (fun j=>(canonicalRegularFinFamily b E η hη j).matrixValue P X)+
      (B₀+B₁*Δ/((N:ℝ)*η^2)))

/-- The canonical deterministic packet is proved from RegularAt and the
physical holomorphic branch; none of its estimates is assumed. -/
theorem exists_canonicalMomentData {k d : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b) (hHol : UpperHolomorphic D) :
    Nonempty (CanonicalMomentData P D E b) := by
  classical
  have hreg (i : CanonicalRegularFin d) : Matrix.trace (b.P*canonicalRegularBb b i)=0 :=
    (canonicalRegularFamily_regular b E 1 (by norm_num) (canonicalRegularIndex d i)).2
  obtain ⟨A,hA,C,hC,hdata⟩ := exists_boundary_moment_family P D E b hR
    (fun i : CanonicalRegularFin d=>(canonicalRegularIndex d i).1.1)
    (fun i : CanonicalRegularFin d=>(canonicalRegularIndex d i).1.2)
    (canonicalRegularBb b) hreg
  obtain ⟨K,CB,P₀,hK,hCB,hP₀,hKn,hKe,hBa,hBb,hφ⟩ := exists_fixed_moment_constants P
    (canonicalRegularBa b) (canonicalRegularBb b) A
    (fun i=>boundarySign b (canonicalRegularIndex d i).1.1)
  obtain ⟨r,c,hr,hc,hboundary⟩ := regular_boundary_matrix_vertical_bound P D E b hR hHol
  obtain ⟨s,c₀,B₀,B₁,hs,hc₀,hB₀,hB₁,hmean⟩ := canonicalRegularFamily_mean_bound P p hP D E b hR hHol
  let Bmax := ∑ i : CanonicalRegularFin d,‖canonicalRegularBa b i‖
  refine ⟨{
    solve := A
    K := K
    CB := CB
    P₀ := P₀
    Pbound := C
    Bbound := Bmax
    Mbound := C
    η₀ := min r s
    CE := 1+c
    B₀ := B₀
    B₁ := B₁
    nonneg := ⟨hK,hCB,hP₀,zero_le_one.trans hC,
      Finset.sum_nonneg (fun i _=>norm_nonneg _),zero_le_one.trans hC,
      lt_min hr hs,by linarith,hB₀,hB₁⟩
    K_norm := hKn
    K_entries := hKe
    Ba_entries := hBa
    Bb_entries := hBb
    Ba_norm := fun i=>Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>norm_nonneg (canonicalRegularBa b j)) (Finset.mem_univ i)
    Mt_norm := fun i=>(hdata i).2.2.1
    functional_norm := fun i=>(hdata i).2.2.2
    functional := hφ
    dyson := fun i=>regular_boundary_dyson P D E b hR _
    stable := hA
    boundary := ?_
    mean := ?_ }⟩
  · intro η hη hsmall s₁
    exact (hboundary η hη (hsmall.trans_le (min_le_left _ _)) s₁).trans
      (mul_le_mul_of_nonneg_right (by linarith) hη.le)
  · intro N hN X hX η Δ hη hsmall hΔ herr i
    rw [canonicalRegularFinFamily_energy]
    exact hmean N hN X hX η Δ hη (hsmall.trans_le (min_le_right _ _)) hΔ herr
      (canonicalRegularIndex d i)

end PolynomialWigner
