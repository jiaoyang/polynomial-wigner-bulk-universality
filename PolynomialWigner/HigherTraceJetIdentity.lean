import PolynomialWigner.ThreeResolventJets
import PolynomialWigner.ActualTraceCutBounds

/-! Genuine higher derivatives of the cyclic first trace cut. -/
noncomputable section
namespace PolynomialWigner
namespace ThreeResolventWord
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The sum of the two cyclic inverse-pencil cuts has exactly the
supported three-resolvent derivatives at every mixed order. -/
theorem inverse_pencil_sum_jet_eq_supported
    (L : Bool → Fin 3 → A) (Ba Bb : Bool → A) (U : Bool → A)
    (h : ∀ (v : Bool) (x y : ℝ) s, IsUnit (L v s-x•U false-y•U true))
    (φ : A →L[ℝ] ℂ) (F : BivariateSmoothJet)
    (hzero : ∀ x y, F.value (0,0) x y =
      φ (tripleValue (L false) (Ba false) (Bb false) U x y+
        tripleValue (L true) (Ba true) (Bb true) U x y)) (q : ℕ × ℕ) (x y : ℝ) :
    F.value q x y = φ
      (eval (fun s => inverseTriple (L false) U s x y)
        (fun b => pairTriple (L false) (Ba false) (Bb false) U b x y)
        (tripleValue (L false) (Ba false) (Bb false) U x y) U (mixedTriple q)+
       eval (fun s => inverseTriple (L true) U s x y)
        (fun b => pairTriple (L true) (Ba true) (Bb true) U b x y)
        (tripleValue (L true) (Ba true) (Bb true) U x y) U (mixedTriple q)) := by
  let E := fun v x y e => eval (fun s => inverseTriple (L v) U s x y)
    (fun b => pairTriple (L v) (Ba v) (Bb v) U b x y)
    (tripleValue (L v) (Ba v) (Bb v) U x y) U e
  have hx (v : Bool) (s : Fin 3) (x y : ℝ) :
      HasDerivAt (fun t => inverseTriple (L v) U s t y)
        (inverseTriple (L v) U s x y*U false*inverseTriple (L v) U s x y) x :=
    ResolventExpression.hasDerivAt_eval₂_x (.inverse (L v s)) (U false) (U true) x y (h v x y s)
  have hy (v : Bool) (s : Fin 3) (x y : ℝ) :
      HasDerivAt (fun t => inverseTriple (L v) U s x t)
        (inverseTriple (L v) U s x y*U true*inverseTriple (L v) U s x y) y :=
    ResolventExpression.hasDerivAt_eval₂_y (.inverse (L v s)) (U false) (U true) x y (h v x y s)
  have hex (v : Bool) (e : ThreeResolventWord) (x y : ℝ) :
      HasDerivAt (fun t => E v t y e) (E v x y (differentiate false e)) x :=
    hasDerivAt_eval e _ _ _ U false x (fun s => hx v s x y)
      (hasDerivAt_pair _ _ (Ba v) _ x (hx v 0 x y) (hx v 1 x y))
      (hasDerivAt_pair _ _ (Bb v) _ x (hx v 1 x y) (hx v 2 x y))
      (hasDerivAt_triple _ (Ba v) (Bb v) _ x (fun s => hx v s x y))
  have hey (v : Bool) (e : ThreeResolventWord) (x y : ℝ) :
      HasDerivAt (fun t => E v x t e) (E v x y (differentiate true e)) y :=
    hasDerivAt_eval e _ _ _ U true y (fun s => hy v s x y)
      (hasDerivAt_pair _ _ (Ba v) _ y (hy v 0 x y) (hy v 1 x y))
      (hasDerivAt_pair _ _ (Bb v) _ y (hy v 1 x y) (hy v 2 x y))
      (hasDerivAt_triple _ (Ba v) (Bb v) _ y (fun s => hy v s x y))
  have hbase (b : ℕ) : ∀ x y, F.value (0,b) x y =
      φ (E false x y ((differentiate true)^[b] .triple)+E true x y ((differentiate true)^[b] .triple)) := by
    induction b with
    | zero => exact hzero
    | succ b ih =>
      intro x y
      have hd := F.deriv_y (0,b) x y
      have he : (fun t => F.value (0,b) x t) = fun t =>
          φ (E false x t ((differentiate true)^[b] .triple)+E true x t ((differentiate true)^[b] .triple)) :=
        funext (ih x)
      rw [he] at hd
      have hw := φ.hasFDerivAt.comp_hasDerivAt y
        ((hey false ((differentiate true)^[b] .triple) x y).add (hey true ((differentiate true)^[b] .triple) x y))
      simpa only [Function.iterate_succ_apply'] using hd.unique hw
  rcases q with ⟨a,b⟩
  induction a generalizing x y with
  | zero => exact hbase b x y
  | succ a ih =>
    have hd := F.deriv_x (a,b) x y
    have he : (fun t => F.value (a,b) t y) = fun t =>
        φ (E false t y (mixedTriple (a,b))+E true t y (mixedTriple (a,b))) :=
      funext (fun t => ih t y)
    rw [he] at hd
    have hw := φ.hasFDerivAt.comp_hasDerivAt x
      ((hex false (mixedTriple (a,b)) x y).add (hex true (mixedTriple (a,b)) x y))
    simpa only [mixedTriple,Function.iterate_succ_apply'] using hd.unique hw

/-- Ring homomorphisms transport the cut expression without changing it. -/
theorem map_eval {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (G : Fin 3 → A) (Y : Bool → A) (Z : A) (U : Bool → A) (e : ThreeResolventWord) :
    f (eval G Y Z U e) = eval (fun s => f (G s)) (fun b => f (Y b)) (f Z) (fun b => f (U b)) e := by
  induction e with
  | single s => rfl
  | pair b => rfl
  | triple => rfl
  | add e g he hg => simp only [eval,map_add,he,hg]
  | join b e g he hg => simp only [eval,map_mul,he,hg]

theorem map_eval_algEquiv {A B : Type*} [Semiring A] [Semiring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A ≃ₐ[ℂ] B) (G : Fin 3 → A) (Y : Bool → A) (Z : A) (U : Bool → A) (e : ThreeResolventWord) :
    f (eval G Y Z U e) = eval (fun s => f (G s)) (fun b => f (Y b)) (f Z) (fun b => f (U b)) e :=
  map_eval f.toRingHom G Y Z U e

end ThreeResolventWord
end PolynomialWigner
