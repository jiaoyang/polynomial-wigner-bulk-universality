import PolynomialWigner.SupportedResolventWords

/-! Supported words evaluate to the actual mixed derivatives of resolvent jets. -/
noncomputable section
namespace PolynomialWigner
namespace SupportedResolventWord
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Product-rule soundness of supported-word differentiation. -/
theorem hasDerivAt_eval (e : SupportedResolventWord) (G : Bool → ℝ → A)
    (Y : ℝ → A) (U : Bool → A) (b : Bool) (x : ℝ)
    (hG : ∀ s, HasDerivAt (G s) (G s x * U b * G s x) x)
    (hY : HasDerivAt Y (G false x * U b * Y x + Y x * U b * G true x) x) :
    HasDerivAt (fun t => eval (fun s => G s t) (Y t) U e)
      (eval (fun s => G s x) (Y x) U (differentiate b e)) x := by
  induction e with
  | zero => exact hasDerivAt_const x 0
  | single s => exact hG s
  | regular => exact hY
  | add e f he hf => exact he.add hf
  | join c e f he hf =>
    simpa only [differentiate,eval] using (he.mul_const (U c)).mul hf

/-- The canonical mixed supported word for derivatives of the regular atom. -/
def mixedRegular (p : ℕ × ℕ) : SupportedResolventWord :=
  (differentiate false)^[p.1] ((differentiate true)^[p.2] .regular)

/-- Exactly one long block survives any number of actual mixed derivatives. -/
theorem mixedRegular_degree (p : ℕ × ℕ) : regularDegree (mixedRegular p) ≤ 1 :=
  (regularDegree_iterate _ _ _).trans (regularDegree_iterate _ _ _)

/-- A smooth jet whose zeroth derivative is the actual regular observable
has exactly the supported-word derivatives. This is proved by uniqueness of
ordinary derivatives, rather than taking a cut representation as a premise. -/
theorem jet_eq_supported_words (F : BivariateSmoothJet) (G : Bool → ℝ → ℝ → A)
    (Y : ℝ → ℝ → A) (U : Bool → A) (φ : A →L[ℝ] ℂ)
    (hGx : ∀ s x y, HasDerivAt (fun t => G s t y) (G s x y*U false*G s x y) x)
    (hGy : ∀ s x y, HasDerivAt (fun t => G s x t) (G s x y*U true*G s x y) y)
    (hYx : ∀ x y, HasDerivAt (fun t => Y t y)
      (G false x y*U false*Y x y + Y x y*U false*G true x y) x)
    (hYy : ∀ x y, HasDerivAt (fun t => Y x t)
      (G false x y*U true*Y x y + Y x y*U true*G true x y) y)
    (hzero : ∀ x y, F.value (0,0) x y = φ (Y x y)) (p : ℕ × ℕ) (x y : ℝ) :
    F.value p x y = φ (eval (fun s => G s x y) (Y x y) U (mixedRegular p)) := by
  have hbase (b : ℕ) : ∀ x y, F.value (0,b) x y =
      φ (eval (fun s => G s x y) (Y x y) U ((differentiate true)^[b] .regular)) := by
    induction b with
    | zero => exact hzero
    | succ b ih =>
      intro x y
      have hd := F.deriv_y (0,b) x y
      have he : (fun t => F.value (0,b) x t) =
          fun t => φ (eval (fun s => G s x t) (Y x t) U ((differentiate true)^[b] .regular)) :=
        funext (ih x)
      rw [he] at hd
      have hw := φ.hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_eval ((differentiate true)^[b] .regular) (fun s t => G s x t)
          (fun t => Y x t) U true y (fun s => hGy s x y) (hYy x y))
      simpa only [Function.iterate_succ_apply'] using hd.unique hw
  rcases p with ⟨a,b⟩
  induction a generalizing x y with
  | zero => exact hbase b x y
  | succ a ih =>
    have hd := F.deriv_x (a,b) x y
    have he : (fun t => F.value (a,b) t y) =
        fun t => φ (eval (fun s => G s t y) (Y t y) U (mixedRegular (a,b))) :=
      funext (fun t => ih t y)
    rw [he] at hd
    have hw := φ.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_eval (mixedRegular (a,b)) (fun s t => G s t y)
        (fun t => Y t y) U false x (fun s => hGx s x y) (hYx x y))
    simpa only [mixedRegular,Function.iterate_succ_apply'] using hd.unique hw

/-- A fixed pair of affine inverse pencils. -/
def inversePair [CompleteSpace A] (Ls Lt : A) (U : Bool → A) (s : Bool) (x y : ℝ) : A :=
  Ring.inverse ((if s then Lt else Ls) - x • U false - y • U true)

def regularPair [CompleteSpace A] (Ls Lt B : A) (U : Bool → A) (x y : ℝ) : A :=
  inversePair Ls Lt U false x y * B * inversePair Ls Lt U true x y

variable [CompleteSpace A]

theorem inversePair_hasDerivAt_x (Ls Lt : A) (U : Bool → A) (s : Bool) (x y : ℝ)
    (h : IsUnit ((if s then Lt else Ls)-x•U false-y•U true)) :
    HasDerivAt (fun t => inversePair Ls Lt U s t y)
      (inversePair Ls Lt U s x y*U false*inversePair Ls Lt U s x y) x :=
  ResolventExpression.hasDerivAt_eval₂_x (.inverse (if s then Lt else Ls))
    (U false) (U true) x y h

theorem inversePair_hasDerivAt_y (Ls Lt : A) (U : Bool → A) (s : Bool) (x y : ℝ)
    (h : IsUnit ((if s then Lt else Ls)-x•U false-y•U true)) :
    HasDerivAt (fun t => inversePair Ls Lt U s x t)
      (inversePair Ls Lt U s x y*U true*inversePair Ls Lt U s x y) y :=
  ResolventExpression.hasDerivAt_eval₂_y (.inverse (if s then Lt else Ls))
    (U false) (U true) x y h

theorem regularPair_hasDerivAt_x (Ls Lt B : A) (U : Bool → A) (x y : ℝ)
    (h : ∀ s : Bool, IsUnit ((if s then Lt else Ls)-x•U false-y•U true)) :
    HasDerivAt (fun t => regularPair Ls Lt B U t y)
      (inversePair Ls Lt U false x y*U false*regularPair Ls Lt B U x y +
        regularPair Ls Lt B U x y*U false*inversePair Ls Lt U true x y) x := by
  have hd := ((inversePair_hasDerivAt_x Ls Lt U false x y (h false)).mul_const B).mul
    (inversePair_hasDerivAt_x Ls Lt U true x y (h true))
  convert hd using 1; simp only [regularPair,mul_assoc]

theorem regularPair_hasDerivAt_y (Ls Lt B : A) (U : Bool → A) (x y : ℝ)
    (h : ∀ s : Bool, IsUnit ((if s then Lt else Ls)-x•U false-y•U true)) :
    HasDerivAt (fun t => regularPair Ls Lt B U x t)
      (inversePair Ls Lt U false x y*U true*regularPair Ls Lt B U x y +
        regularPair Ls Lt B U x y*U true*inversePair Ls Lt U true x y) y := by
  have hd := ((inversePair_hasDerivAt_y Ls Lt U false x y (h false)).mul_const B).mul
    (inversePair_hasDerivAt_y Ls Lt U true x y (h true))
  convert hd using 1; simp only [regularPair,mul_assoc]

/-- The supported word formula applies directly to the actual inverse-pencil
jet certified earlier, at every mixed derivative order. -/
theorem inverse_pencil_jet_eq_supported (Ls Lt B : A) (U : Bool → A)
    (h : ∀ (x y : ℝ) (s : Bool), IsUnit ((if s then Lt else Ls)-x•U false-y•U true))
    (φ : A →L[ℝ] ℂ) (F : BivariateSmoothJet)
    (hzero : ∀ x y, F.value (0,0) x y = φ (regularPair Ls Lt B U x y))
    (p : ℕ × ℕ) (x y : ℝ) :
    F.value p x y = φ (eval (fun s => inversePair Ls Lt U s x y)
      (regularPair Ls Lt B U x y) U (mixedRegular p)) :=
  jet_eq_supported_words F (inversePair Ls Lt U) (regularPair Ls Lt B U) U φ
    (fun s x y => inversePair_hasDerivAt_x Ls Lt U s x y (h x y s))
    (fun s x y => inversePair_hasDerivAt_y Ls Lt U s x y (h x y s))
    (fun x y => regularPair_hasDerivAt_x Ls Lt B U x y (h x y))
    (fun x y => regularPair_hasDerivAt_y Ls Lt B U x y (h x y)) hzero p x y

end SupportedResolventWord
end PolynomialWigner
