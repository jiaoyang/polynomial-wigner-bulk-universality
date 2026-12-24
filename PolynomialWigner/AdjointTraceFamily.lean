import PolynomialWigner.SchurTraceFamily

/-! A canonical adjoint-closed finite trace family for the Schur estimates. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

def adjointClosedMatrices {d : ℕ} {ι : Type*} (B : ι → InternalMatrix d)
    (v : ι × Bool) : InternalMatrix d := if v.2 then (B v.1).conjTranspose else B v.1

 theorem adjointClosedMatrices_star {d : ℕ} {ι : Type*} (B : ι → InternalMatrix d) (v : ι × Bool) :
    (adjointClosedMatrices B v).conjTranspose=adjointClosedMatrices B (v.1,!v.2) := by
  rcases v with ⟨v,b⟩
  cases b <;> simp [adjointClosedMatrices]

 theorem adjointClosedMatrices_l2_bound {d : ℕ} {ι : Type*} (B : ι → InternalMatrix d)
    (b : ℝ) (hb : 0≤b) (hB : ∀ i,L2ActionBound (B i) b) (v : ι × Bool) :
    L2ActionBound (adjointClosedMatrices B v) b := by
  rcases v with ⟨i,c⟩
  cases c
  · exact hB i
  · exact (hB i).conjTranspose hb

/-- The regularity constraint on the deterministic internal observable is
preserved by the finite adjoint closure. -/
theorem trace_regular_adjoint {d : ℕ} (Q B : InternalMatrix d)
    (hQ : Q.conjTranspose=Q) (hB : Matrix.trace (Q*B)=0) : Matrix.trace (Q*B.conjTranspose)=0 := by
  have h := congrArg star hB
  rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hQ,star_zero,Matrix.trace_mul_comm] at h
  exact h

theorem adjointClosedMatrices_regular {d : ℕ} {ι : Type*} (Q : InternalMatrix d)
    (hQ : Q.conjTranspose=Q) (B : ι → InternalMatrix d) (hB : ∀ i,Matrix.trace (Q*B i)=0)
    (v : ι × Bool) : Matrix.trace (Q*adjointClosedMatrices B v)=0 := by
  rcases v with ⟨i,b⟩
  cases b
  · exact hB i
  · exact trace_regular_adjoint Q (B i) hQ (hB i)

/-- Every trace in the chosen family has two regular deterministic factors. -/
theorem schurTraceFamily_regular {d : ℕ} {ι : Type*} (Q : InternalMatrix d)
    (hQ : Q.conjTranspose=Q) (B : ι → InternalMatrix d) (hB : ∀ i,Matrix.trace (Q*B i)=0)
    (E η : ℝ) (hη : 0<η) (j : (Bool × Bool) × ((ι × Bool) × (ι × Bool))) :
    Matrix.trace (Q*(schurTraceFamily (adjointClosedMatrices B) E η hη j).Ba)=0 ∧
      Matrix.trace (Q*(schurTraceFamily (adjointClosedMatrices B) E η hη j).Bb)=0 :=
  ⟨adjointClosedMatrices_regular Q hQ B hB j.2.1,
    trace_regular_adjoint Q _ hQ (adjointClosedMatrices_regular Q hQ B hB j.2.2)⟩

/-- All actual cyclic cut bounds are obtained with the same canonical random
trace size. No trace estimate or pair/triple estimate is assumed. -/
theorem Pencil.SchurRepresentation.canonical_regularWordCutBounds {k d N : ℕ}
    {ι : Type*} [Fintype ι] {P : Pencil k d}
    (z : EntryIndex k N → ℂ) (hN : 0<N)
    (S : P.SchurRepresentation (hermitianMatricesFromEntries z))
    (B : ι → InternalMatrix d) (E η a b v M : ℝ) (hη : 0<η) (hηone : η≤1)
    (ha : 0≤a) (hb : 0≤b) (hv : 0≤v) (hM : 0≤M)
    (hD : L2ActionBound S.D a) (hDs : L2ActionBound S.D.conjTranspose a)
    (hV : L2ActionBound S.V v) (hVs : L2ActionBound S.V.conjTranspose v)
    (hB : ∀ i,L2ActionBound (B i) b)
    (hdiag : ∀ i,‖((P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) (hermitianMatricesFromEntries z))⁻¹) i i‖≤M)
    (hsingle : ∀ (s:Bool) i j,‖P.physicalResolvent (schurSignedParameter E η s)
      (hermitianMatricesFromEntries z) i j‖≤M)
    (j : (Bool × Bool) × ((ι × Bool) × (ι × Bool))) :
    RegularWordCutBounds P (schurTraceFamily (adjointClosedMatrices B) E η hη j) z M η
      (regularTraceSize (fun j=>(schurTraceFamily (adjointClosedMatrices B) E η hη j).matrixValue P
        (hermitianMatricesFromEntries z)))
      ((d+1:ℝ)*schurRowConstant a v M*b)
      ((d+1:ℝ)*(schurPairHSConstant d a b v M)^2)
      ((d+1:ℝ)*schurRowConstant a v M*b*b*schurOperatorConstant a v)
      ((d+1:ℝ)*(schurPairHSConstant d a b v M*b*schurOperatorConstant a v)^2) := by
  let T := schurTraceFamily (adjointClosedMatrices B) E η hη j
  have hmem (A : InternalMatrix d) (hA : A=T.Ba ∨ A=T.Bb) : ∃ i,A=adjointClosedMatrices B i := by
    rcases hA with rfl | rfl
    · exact ⟨j.2.1,rfl⟩
    · exact ⟨(j.2.2.1,!j.2.2.2),adjointClosedMatrices_star B j.2.2⟩
  apply S.regularWordCutBounds z T E η _ a b v M hη hηone (one_le_regularTraceSize _) ha hb hv hM
    _ hD hDs hV hVs _ hdiag _ _
  · intro ζ hζ
    rcases hζ with rfl | rfl
    · refine ⟨if j.1.1 then -η else η,?_,rfl⟩
      cases j.1.1 <;> simp
    · refine ⟨if j.1.2 then -η else η,?_,rfl⟩
      cases j.1.2 <;> simp
  · intro A hA
    obtain ⟨i,rfl⟩ := hmem A hA
    exact adjointClosedMatrices_l2_bound B b hb hB i
  · intro s i l
    cases s
    · exact hsingle j.1.1 i l
    · exact hsingle j.1.2 i l
  · intro A hA s t
    obtain ⟨i,rfl⟩ := hmem A hA
    exact schurTraceFamily_four_trace_bound P (hermitianMatricesFromEntries z) hN
      (adjointClosedMatrices B) E η hη i s t

end PolynomialWigner
