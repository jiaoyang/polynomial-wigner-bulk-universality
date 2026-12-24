import PolynomialWigner.ThreeResolventCuts

/-! The three-resolvent cut grammar computes genuine mixed derivatives. -/
noncomputable section
namespace PolynomialWigner
namespace ThreeResolventWord
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Derivative uniqueness identifies every mixed jet with the differentiated
three-resolvent word; no formal derivative assumption is needed. -/
theorem jet_eq_supported (F : BivariateSmoothJet) (G : Fin 3 → ℝ → ℝ → A)
    (Y : Bool → ℝ → ℝ → A) (Z : ℝ → ℝ → A) (U : Bool → A) (φ : A →L[ℝ] ℂ)
    (hGx : ∀ s x y, HasDerivAt (fun t => G s t y) (G s x y*U false*G s x y) x)
    (hGy : ∀ s x y, HasDerivAt (fun t => G s x t) (G s x y*U true*G s x y) y)
    (hY0x : ∀ x y, HasDerivAt (fun t => Y false t y)
      (G 0 x y*U false*Y false x y+Y false x y*U false*G 1 x y) x)
    (hY0y : ∀ x y, HasDerivAt (fun t => Y false x t)
      (G 0 x y*U true*Y false x y+Y false x y*U true*G 1 x y) y)
    (hY1x : ∀ x y, HasDerivAt (fun t => Y true t y)
      (G 1 x y*U false*Y true x y+Y true x y*U false*G 2 x y) x)
    (hY1y : ∀ x y, HasDerivAt (fun t => Y true x t)
      (G 1 x y*U true*Y true x y+Y true x y*U true*G 2 x y) y)
    (hZx : ∀ x y, HasDerivAt (fun t => Z t y)
      ((G 0 x y*U false*Z x y+Y false x y*U false*Y true x y)+Z x y*U false*G 2 x y) x)
    (hZy : ∀ x y, HasDerivAt (fun t => Z x t)
      ((G 0 x y*U true*Z x y+Y false x y*U true*Y true x y)+Z x y*U true*G 2 x y) y)
    (hzero : ∀ x y, F.value (0,0) x y = φ (Z x y)) (q : ℕ × ℕ) (x y : ℝ) :
    F.value q x y = φ (eval (fun s => G s x y) (fun s => Y s x y) (Z x y) U (mixedTriple q)) := by
  have hbase (b : ℕ) : ∀ x y, F.value (0,b) x y =
      φ (eval (fun s => G s x y) (fun s => Y s x y) (Z x y) U ((differentiate true)^[b] .triple)) := by
    induction b with
    | zero => exact hzero
    | succ b ih =>
      intro x y
      have hd := F.deriv_y (0,b) x y
      have he : (fun t => F.value (0,b) x t) = fun t =>
          φ (eval (fun s => G s x t) (fun s => Y s x t) (Z x t) U ((differentiate true)^[b] .triple)) :=
        funext (ih x)
      rw [he] at hd
      have hw := φ.hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_eval ((differentiate true)^[b] .triple) (fun s t => G s x t)
          (fun s t => Y s x t) (fun t => Z x t) U true y (fun s => hGy s x y)
          (hY0y x y) (hY1y x y) (hZy x y))
      simpa only [Function.iterate_succ_apply'] using hd.unique hw
  rcases q with ⟨a,b⟩
  induction a generalizing x y with
  | zero => exact hbase b x y
  | succ a ih =>
    have hd := F.deriv_x (a,b) x y
    have he : (fun t => F.value (a,b) t y) = fun t =>
        φ (eval (fun s => G s t y) (fun s => Y s t y) (Z t y) U (mixedTriple (a,b))) :=
      funext (fun t => ih t y)
    rw [he] at hd
    have hw := φ.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_eval (mixedTriple (a,b)) (fun s t => G s t y)
        (fun s t => Y s t y) (fun t => Z t y) U false x (fun s => hGx s x y)
        (hY0x x y) (hY1x x y) (hZx x y))
    simpa only [mixedTriple,Function.iterate_succ_apply'] using hd.unique hw

/-- The derivative formula for a product of two actual resolvents. -/
theorem hasDerivAt_pair (G H : ℝ → A) (B U : A) (x : ℝ)
    (hG : HasDerivAt G (G x*U*G x) x) (hH : HasDerivAt H (H x*U*H x) x) :
    HasDerivAt (fun t => G t*B*H t) (G x*U*(G x*B*H x)+(G x*B*H x)*U*H x) x := by
  convert (hG.mul_const B).mul hH using 1 <;> simp only [mul_assoc]

variable [CompleteSpace A]

/-- Three arbitrary inverse pencils with a common physical perturbation. -/
def inverseTriple (L : Fin 3 → A) (U : Bool → A) (s : Fin 3) (x y : ℝ) : A :=
  Ring.inverse (L s-x•U false-y•U true)

def pairTriple (L : Fin 3 → A) (Ba Bb : A) (U : Bool → A) (b : Bool) (x y : ℝ) : A :=
  if b then inverseTriple L U 1 x y*Bb*inverseTriple L U 2 x y
  else inverseTriple L U 0 x y*Ba*inverseTriple L U 1 x y

def tripleValue (L : Fin 3 → A) (Ba Bb : A) (U : Bool → A) (x y : ℝ) : A :=
  inverseTriple L U 0 x y*Ba*inverseTriple L U 1 x y*Bb*inverseTriple L U 2 x y

/-- The word theorem applies to genuine inverse-pencil jets at all orders. -/
theorem inverse_pencil_jet_eq_supported (L : Fin 3 → A) (Ba Bb : A) (U : Bool → A)
    (h : ∀ (x y : ℝ) s, IsUnit (L s-x•U false-y•U true))
    (φ : A →L[ℝ] ℂ) (F : BivariateSmoothJet)
    (hzero : ∀ x y, F.value (0,0) x y = φ (tripleValue L Ba Bb U x y))
    (q : ℕ × ℕ) (x y : ℝ) :
    F.value q x y = φ (eval (fun s => inverseTriple L U s x y)
      (fun b => pairTriple L Ba Bb U b x y) (tripleValue L Ba Bb U x y) U (mixedTriple q)) := by
  have hx (s : Fin 3) (x y : ℝ) : HasDerivAt (fun t => inverseTriple L U s t y)
      (inverseTriple L U s x y*U false*inverseTriple L U s x y) x :=
    ResolventExpression.hasDerivAt_eval₂_x (.inverse (L s)) (U false) (U true) x y (h x y s)
  have hy (s : Fin 3) (x y : ℝ) : HasDerivAt (fun t => inverseTriple L U s x t)
      (inverseTriple L U s x y*U true*inverseTriple L U s x y) y :=
    ResolventExpression.hasDerivAt_eval₂_y (.inverse (L s)) (U false) (U true) x y (h x y s)
  apply jet_eq_supported F (inverseTriple L U) (pairTriple L Ba Bb U) (tripleValue L Ba Bb U) U φ hx hy
    (fun x y => hasDerivAt_pair _ _ Ba (U false) x (hx 0 x y) (hx 1 x y))
    (fun x y => hasDerivAt_pair _ _ Ba (U true) y (hy 0 x y) (hy 1 x y))
    (fun x y => hasDerivAt_pair _ _ Bb (U false) x (hx 1 x y) (hx 2 x y))
    (fun x y => hasDerivAt_pair _ _ Bb (U true) y (hy 1 x y) (hy 2 x y))
    (fun x y => hasDerivAt_triple (fun s t => inverseTriple L U s t y) Ba Bb (U false) x (fun s => hx s x y))
    (fun x y => hasDerivAt_triple (fun s t => inverseTriple L U s x t) Ba Bb (U true) y (fun s => hy s x y))
    hzero q x y

end ThreeResolventWord
end PolynomialWigner
