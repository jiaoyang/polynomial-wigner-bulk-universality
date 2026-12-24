import PolynomialWigner.UniformSchurSourceBounds
import PolynomialWigner.HighHeightSchurSources

/-! Explicit deterministic error scales used in the ordinary bootstrap. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

 def Pencil.entrywiseImprovementScale (P : Pencil k d) (C m r e l : ℝ) : ℝ :=
  max ((d+1:ℝ)^2*m*(m+r)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*e*(m+r))+e))
    ((d+1:ℝ)*(m+r)*l)
 def Pencil.entrywiseInitialScale (P : Pencil k d) (C m e l : ℝ) : ℝ :=
  max (2*(d+1:ℝ)^2*m^2*(‖P.varianceCLM‖*(4*C*(d+1:ℝ)^2*m^2*e)+e))
    (2*(d+1:ℝ)*m*l)
 def Pencil.branchErrorScale (P : Pencil k d) (n t C m r Q A : ℝ) : ℝ :=
  P.entrywiseImprovementScale C m r (P.branchDysonScale n t m Q A) (P.branchLinearScale n t m A)
 def Pencil.highErrorScale (P : Pencil k d) (n T C m A : ℝ) : ℝ :=
  P.entrywiseInitialScale C m (P.highDysonScale n T A) (P.highLinearScale n A)
 def roughRectangleInverseScale (t A : ℝ) : ℝ := 2*(A+A^2/t)
 def rectangleLipschitzScale (n t A K : ℝ) : ℝ := n*(roughRectangleInverseScale t A)^2+K

 theorem Pencil.entrywiseImprovementScale_nonneg (P : Pencil k d) {C m r e l : ℝ}
    (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (he : 0≤e) (hl : 0≤l) :
    0≤P.entrywiseImprovementScale C m r e l := by unfold Pencil.entrywiseImprovementScale; positivity
 theorem Pencil.entrywiseInitialScale_nonneg (P : Pencil k d) {C m e l : ℝ}
    (hC : 0≤C) (hm : 0≤m) (he : 0≤e) (hl : 0≤l) :
    0≤P.entrywiseInitialScale C m e l := by unfold Pencil.entrywiseInitialScale; positivity
 theorem Pencil.branchErrorScale_nonneg (P : Pencil k d) {n t C m r Q A : ℝ}
    (hn : 0≤n) (ht : 0≤t) (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (hQ : 0≤Q) (hA : 0≤A) :
    0≤P.branchErrorScale n t C m r Q A :=
  P.entrywiseImprovementScale_nonneg hC hm hr (P.branchDysonScale_nonneg hn ht hm hQ hA)
    (P.branchLinearScale_nonneg hA)
 theorem Pencil.highErrorScale_nonneg (P : Pencil k d) {n T C m A : ℝ}
    (hn : 0≤n) (hT : 0≤T) (hC : 0≤C) (hm : 0≤m) (hA : 0≤A) :
    0≤P.highErrorScale n T C m A :=
  P.entrywiseInitialScale_nonneg hC hm (P.highDysonScale_nonneg hn hT hA) (P.highLinearScale_nonneg hA)

end PolynomialWigner
