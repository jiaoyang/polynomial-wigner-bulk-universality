import PolynomialWigner.MicroscopicTraceJets
import PolynomialWigner.JetPolynomialGrowth

/-! Genuine entry jets of the scalar hierarchy's finite trace products. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1000000

namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

theorem continuous_hermitianSingleResolventJet
    (p : NCPolynomial k) (hP : P.Realizes p) (ζ : ℂ) (hζ : ζ.im≠0)
    (a : EntryIndex k N)
    (φ : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ →L[ℝ] ℂ) (q : ℕ×ℕ) :
    Continuous (fun z : EntryIndex k N → ℂ=>
      (P.hermitianSingleResolventJet p hP ζ hζ a (fun j=>z j) φ).value q (z a).re (z a).im) := by
  have he (z : EntryIndex k N → ℂ) :
      replaceEntry a (⟨(z a).re,(z a).im⟩:ℂ) (fun j : OtherEntry a=>z j)=z :=
    replaceEntry_original (fun j z=>z j) a z
  simp_rw [P.hermitianSingleResolventJet_supported,he]
  apply φ.continuous.comp
  apply SupportedResolventWord.continuous_eval
  · intro _; exact P.continuous_inverse_evaluate_hermitian p hP ζ hζ
  · exact continuous_const

theorem polynomialBound_hermitianSingleResolventJet
    (p : NCPolynomial k) (hP : P.Realizes p) (ζ : ℂ) (hζ : ζ.im≠0)
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z,1≤R z)
    (hG : NormPolynomialBound R (fun z=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (a : EntryIndex k N)
    (φ : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ →L[ℝ] ℂ) (q : ℕ×ℕ) :
    NormPolynomialBound R (fun z : EntryIndex k N → ℂ=>
      (P.hermitianSingleResolventJet p hP ζ hζ a (fun j=>z j) φ).value q (z a).re (z a).im) := by
  have he (z : EntryIndex k N → ℂ) :
      replaceEntry a (⟨(z a).re,(z a).im⟩:ℂ) (fun j : OtherEntry a=>z j)=z :=
    replaceEntry_original (fun j z=>z j) a z
  simp_rw [P.hermitianSingleResolventJet_supported,he]
  apply NormPolynomialBound.continuousLinearMap
  exact SupportedResolventWord.polynomialBound_eval R hR _ _ _ _ (fun _=>hG) (.constant 0)

theorem hermitianSingleResolventJet_first
    (p : NCPolynomial k) (hP : P.Realizes p) (ζ : ℂ) (hζ : ζ.im≠0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (φ : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ →L[ℝ] ℂ)
    (s : Bool) (x : ℂ) :
    (P.hermitianSingleResolventJet p hP ζ hζ a y₀ φ).value (if s then (0,1) else (1,0)) x.re x.im=
      φ ((P.evaluate ζ (hermitianMatricesFromEntries (replaceEntry a x y₀)))⁻¹*
        P.actualHermitianDirections a s*(P.evaluate ζ (hermitianMatricesFromEntries (replaceEntry a x y₀)))⁻¹) := by
  rw [P.hermitianSingleResolventJet_supported]
  cases s <;> rfl
end Pencil

/-- A normalized projected one-resolvent trace with fixed affine centering.
It includes the article's s_N by taking B=J and scale=1/sigma. -/
structure SingleResolventTraceData (d : ℕ) where
  z : ℂ
  hz : z.im≠0
  B : InternalMatrix d
  scale : ℂ
  shift : ℂ

namespace SingleResolventTraceData
variable {k d N : ℕ} (S : SingleResolventTraceData d) (P : Pencil k d)

def matrixValue (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  S.scale*Matrix.trace (S.B*physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent S.z X))+S.shift

def expression (p : NCPolynomial k) (hP : P.Realizes p) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ) : SmoothTestExpression :=
  .add (.mul (.constant S.scale) (.atom (P.hermitianSingleResolventJet p hP S.z S.hz a y
    (projectedPhysicalTrace (N:ℂ)⁻¹ S.B)) (0,0))) (.constant S.shift)

def jet (p : NCPolynomial k) (hP : P.Realizes p) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ) : BivariateSmoothJet := (S.expression P p hP a y).smoothJet

theorem jet_value (p : NCPolynomial k) (hP : P.Realizes p) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ) (x : ℂ) :
    (S.jet P p hP a y).value (0,0) x.re x.im=
      S.matrixValue P (hermitianMatricesFromEntries (replaceEntry a x y)) := by
  simp only [jet,expression,SmoothTestExpression.smoothJet_value_zero,SmoothTestExpression.eval,
    P.hermitianSingleResolventJet_value,projectedPhysicalTrace_apply,matrixValue,Pencil.physicalResolvent]

theorem continuous_jet (p : NCPolynomial k) (hP : P.Realizes p) (a : EntryIndex k N) (q : ℕ×ℕ) :
    Continuous (fun z : EntryIndex k N → ℂ=>(S.jet P p hP a (fun j=>z j)).value q (z a).re (z a).im) := by
  apply ContinuousTestFamily.smoothJet_value_continuous
  exact .add (.mul (.constant (fun _=>S.scale) continuous_const)
    (.atom _ (0,0) (fun q=>P.continuous_hermitianSingleResolventJet p hP S.z S.hz a _ q)))
    (.constant (fun _=>S.shift) continuous_const)

theorem polynomialBound_jet (p : NCPolynomial k) (hP : P.Realizes p)
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z,1≤R z)
    (hG : NormPolynomialBound R (fun z=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹))
    (a : EntryIndex k N) (q : ℕ×ℕ) :
    NormPolynomialBound R (fun z : EntryIndex k N → ℂ=>(S.jet P p hP a (fun j=>z j)).value q (z a).re (z a).im) := by
  apply PolynomialTestFamily.smoothJet_value_bound _ hR q
  exact .add (.mul (.constant (fun _=>S.scale) (.constant S.scale))
    (.atom _ (0,0) (fun q=>P.polynomialBound_hermitianSingleResolventJet p hP S.z S.hz R hR hG a _ q)))
    (.constant (fun _=>S.shift) (.constant S.shift))

end SingleResolventTraceData

namespace SmoothTestExpression

def product : List SmoothTestExpression → SmoothTestExpression
  | [] => .constant 1
  | e::l => .mul e (product l)

@[simp] theorem eval_product (l : List SmoothTestExpression) (x y : ℝ) :
    eval x y (product l)=(l.map (eval x y)).prod := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [product,eval,List.map_cons,List.prod_cons,ih]
end SmoothTestExpression

namespace ContinuousTestFamily
variable {Z : Type*} [TopologicalSpace Z] {x y : Z → ℝ}
theorem product {ι : Type*} (l : List ι) (e : ι → Z → SmoothTestExpression)
    (he : ∀ i∈l,ContinuousTestFamily x y (e i)) :
    ContinuousTestFamily x y (fun z=>SmoothTestExpression.product (l.map (fun i=>e i z))) := by
  induction l with
  | nil => exact .constant (fun _=>1) continuous_const
  | cons i l ih => exact .mul (he i (by simp)) (ih (fun j hj=>he j (by simp [hj])))
end ContinuousTestFamily
namespace PolynomialTestFamily
variable {Z : Type*} {R x y : Z → ℝ}
theorem product {ι : Type*} (l : List ι) (e : ι → Z → SmoothTestExpression)
    (he : ∀ i∈l,PolynomialTestFamily R x y (e i)) :
    PolynomialTestFamily R x y (fun z=>SmoothTestExpression.product (l.map (fun i=>e i z))) := by
  induction l with
  | nil => exact .constant (fun _=>1) (.constant 1)
  | cons i l ih => exact .mul (he i (by simp)) (ih (fun j hj=>he j (by simp [hj])))
end PolynomialTestFamily

section Product
variable {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)

def singleTraceProductValue (l : List (SingleResolventTraceData d))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : ℂ := (l.map (fun S=>S.matrixValue P X)).prod

def singleTraceProductJet (l : List (SingleResolventTraceData d)) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ) : BivariateSmoothJet :=
  (SmoothTestExpression.product (l.map (fun S=>.atom (S.jet P p hP a y) (0,0)))).smoothJet

theorem singleTraceProductJet_value (l : List (SingleResolventTraceData d)) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ) (x : ℂ) :
    (singleTraceProductJet P p hP l a y).value (0,0) x.re x.im=
      singleTraceProductValue P l (hermitianMatricesFromEntries (replaceEntry a x y)) := by
  simp only [singleTraceProductJet,SmoothTestExpression.smoothJet_value_zero,SmoothTestExpression.eval_product,
    List.map_map,Function.comp_def,SmoothTestExpression.eval,SingleResolventTraceData.jet_value,singleTraceProductValue]

def singleEntryProductJet (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))
    (v : EntryIndex k N × Bool) (y : OtherEntry v.1 → ℂ) : BivariateSmoothJet :=
  (SmoothTestExpression.mul
    (.atom (P.hermitianSingleResolventJet p hP ζ hζ v.1 y
      (normalizedFullTracePairing N (P.actualHermitianDirections v.1 v.2))) (0,0))
    (.atom (singleTraceProductJet P p hP l v.1 y) (0,0))).smoothJet

def singleEntryProductDerivative (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))
    (v : EntryIndex k N × Bool) (q : ℕ×ℕ) : (EntryIndex k N → ℂ) → ℂ :=
  entryJetObservable v.1 (singleEntryProductJet P p hP ζ hζ l v) q

theorem singleEntryProductDerivative_frozen (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))
    (v : EntryIndex k N × Bool) (q : ℕ×ℕ) (y : OtherEntry v.1 → ℂ) (x : ℂ) :
    (singleEntryProductJet P p hP ζ hζ l v y).value q x.re x.im=
      singleEntryProductDerivative P p hP ζ hζ l v q (replaceEntry v.1 x y) :=
  (entryJetObservable_replaceEntry v.1 _ q y x).symm

theorem continuous_singleTraceProductJet (l : List (SingleResolventTraceData d)) (a : EntryIndex k N) (q : ℕ×ℕ) :
    Continuous (fun z : EntryIndex k N → ℂ=>(singleTraceProductJet P p hP l a (fun j=>z j)).value q (z a).re (z a).im) := by
  apply ContinuousTestFamily.smoothJet_value_continuous
  exact ContinuousTestFamily.product (x:=fun z : EntryIndex k N → ℂ=>(z a).re)
    (y:=fun z : EntryIndex k N → ℂ=>(z a).im) l (fun S (z : EntryIndex k N → ℂ)=>.atom (S.jet P p hP a (fun j=>z j)) (0,0))
    (fun S _=>.atom _ _ (fun q=>S.continuous_jet P p hP a q))

theorem polynomialBound_singleTraceProductJet (l : List (SingleResolventTraceData d))
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z,1≤R z)
    (hG : ∀ S∈l,NormPolynomialBound R (fun z=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹))
    (a : EntryIndex k N) (q : ℕ×ℕ) :
    NormPolynomialBound R (fun z : EntryIndex k N → ℂ=>(singleTraceProductJet P p hP l a (fun j=>z j)).value q (z a).re (z a).im) := by
  apply PolynomialTestFamily.smoothJet_value_bound _ hR q
  exact PolynomialTestFamily.product (R:=R) (x:=fun z : EntryIndex k N → ℂ=>(z a).re)
    (y:=fun z : EntryIndex k N → ℂ=>(z a).im) l (fun S (z : EntryIndex k N → ℂ)=>.atom (S.jet P p hP a (fun j=>z j)) (0,0))
    (fun S hS=>.atom _ _ (fun q=>S.polynomialBound_jet P p hP R hR (hG S hS) a q))

theorem continuous_singleEntryProductDerivative (ζ : ℂ) (hζ : ζ.im≠0)
    (l : List (SingleResolventTraceData d)) (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :
    Continuous (singleEntryProductDerivative P p hP ζ hζ l v q) := by
  apply ContinuousTestFamily.smoothJet_value_continuous
  exact .mul (.atom _ _ (fun q=>P.continuous_hermitianSingleResolventJet p hP ζ hζ v.1 _ q))
    (.atom _ _ (fun q=>continuous_singleTraceProductJet P p hP l v.1 q))

theorem polynomialBound_singleEntryProductDerivative (ζ : ℂ) (hζ : ζ.im≠0)
    (l : List (SingleResolventTraceData d)) (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z,1≤R z)
    (hζG : NormPolynomialBound R (fun z=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hG : ∀ S∈l,NormPolynomialBound R (fun z=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹))
    (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :
    NormPolynomialBound R (singleEntryProductDerivative P p hP ζ hζ l v q) := by
  apply PolynomialTestFamily.smoothJet_value_bound _ hR q
  exact .mul (.atom _ _ (fun q=>P.polynomialBound_hermitianSingleResolventJet p hP ζ hζ R hR hζG v.1 _ q))
    (.atom _ _ (fun q=>polynomialBound_singleTraceProductJet P p hP l R hR hG v.1 q))
end Product

end PolynomialWigner
