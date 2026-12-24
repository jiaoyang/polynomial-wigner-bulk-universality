import PolynomialWigner_Paper.Cofactor
import PolynomialWigner_Paper.IncidenceDerivative
import PolynomialWigner_Paper.RankLift

/-! At the generic point of every irreducible divisor the kernel has a
full-row-rank representative, and the complementary factor is nonzero. -/
noncomputable section
namespace PolynomialWigner.Paper45.Incidence
open scoped Matrix
open Matrix
set_option maxHeartbeats 2000000
variable {k d n : ℕ} {K : Type*} [Field K] [Algebra ℂ K] (f : EntryRing k n →ₐ[ℂ] K)

def genericPencil (A : Fin k → Mat d d ℂ) (n : ℕ) :=
  pencil (extend A) (inputs k n)

theorem reducePencil (A : Fin k → Mat d d ℂ) :
    (genericPencil A n).map f.toRingHom = pencil (extend A) ((inputs k n).map f) := by
  rw [genericPencil,mapPencil]
  have he : (fun i => (extend A i : Mat d d (EntryRing k n)).map f.toRingHom) =
      (extend A : Fin k → Mat d d K) :=
    funext fun i => Matrix.ext fun _ _ => f.commutes _
  rw [he]
  rfl

theorem liftEquation (A : Fin k → Mat d d ℂ) (Y : Mat d n (EntryRing k n))
    (g : EntryRing k n) (hker : ∀ x, f x = 0 ↔ g ∣ x)
    (hy : Y.map f = action (extend A) (Y.map f) * (inputs k n).map f) :
    ∃ b, Y - action (extend A) Y * inputs k n = g • b := by
  let Z := Y - action (extend A) Y * inputs k n
  have hz : Z.map f = 0 := by
    have hmul : (action (extend A) Y * inputs k n).map f =
        (action (extend A) Y).map f * (inputs k n).map f := Matrix.map_mul (f:=f.toRingHom)
    unfold Z
    rw [Matrix.map_sub _ (map_sub f), hmul, mapEvalAction,sub_eq_zero]
    exact hy
  have hdiv (i j) : g ∣ Z i j := (hker _).mp (congrArg (fun M => M i j) hz)
  choose b hb using hdiv
  exact ⟨b, Matrix.ext fun i j => hb i j⟩

theorem divisorAnalysis (A : Fin k → Mat d d ℂ) (hi : SimpleTuple A)
    (hn : d*d+1 < n) (g h : EntryRing k n) (hg : g ≠ 0)
    (hM : monicDet A (genericTuple k n) = g * h)
    (hker : ∀ x, f x = 0 ↔ g ∣ x) (hc : Clears f.toRingHom) :
    f h ≠ 0 ∧ ∃ Y : Mat d n (EntryRing k n),
      Y.map f = action (extend A) (Y.map f) * (inputs k n).map f ∧
      ∃ C, action (extend A) (Y.map f) * C = (1 : Mat d d K) := by
  let M := genericPencil A n
  let A' : Fin k → Mat d d K := extend A
  let H := (inputs k n).map f
  have hA : SimpleTuple A' := absoluteIrreducible A hi
  have he : M.det = g * h := (pencilDet A (genericTuple k n)).trans hM
  have hfg : f g = 0 := (hker _).mpr (dvd_refl _)
  have hz : (M.map f.toRingHom).det = 0 := by
    change (f.toRingHom.mapMatrix M).det = _
    rw [← RingHom.map_det,he]
    change f (g*h) = 0
    rw [map_mul,hfg,zero_mul]
  obtain ⟨r,U,V,hu,hz',hr⟩ := liftKernel f.toRingHom hc M hz
  let Y := U * V
  have hm : Y.map f = U.map f * V.map f := Matrix.map_mul (f:=f.toRingHom)
  have hm' : U.map f * V.map f ≠ 0 := hu
  have hk : M.map f.toRingHom *ᵥ col (U.map f * V.map f) = 0 := hz'
  have hinc : U.map f * V.map f = action A' (U.map f * V.map f) * H := by
    rw [← incidence_iff,← reducePencil f A]
    exact hk
  have hy : Y.map f = action A' (Y.map f) * H := by rw [hm]; exact hinc
  obtain ⟨b,hb⟩ := liftEquation f A Y g hker hy
  have ht := fun W => tangentInclusion f W A U V b g hfg hb
  have hfull := fullRank A' hA H (U.map f) (V.map f) (b.map f) hm' hinc hr hn ht
  refine ⟨?_,Y,hy,?_⟩
  · have hl : M *ᵥ col Y = g • col b := by
      unfold M genericPencil
      rw [kernelEquation,hb]
      rfl
    apply cofactorSurvives f.toRingHom M (col Y) (col b) g h hg he hl
    · intro h0
      apply hm'
      rw [← hm]
      exact Matrix.ext fun i j => congrFun h0 (i,j)
    · change _ *ᵥ col (Y.map f) = _
      rw [hm]
      exact hk
    · change ∀ z, ∃ x, ∃ t : K, (genericPencil A n).map f.toRingHom *ᵥ x -
        t • col (b.map f) = z
      rw [reducePencil]
      exact spanning A' H _ _ _ hinc hfull ht
  · rw [hm]
    exact actionRightInverse A' _ H hinc hfull

#print axioms divisorAnalysis
end PolynomialWigner.Paper45.Incidence
