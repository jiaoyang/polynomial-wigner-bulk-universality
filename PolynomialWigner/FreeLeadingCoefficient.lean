import PolynomialWigner.FreePolynomialCentralizer
import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Data.List.Shortlex
import Mathlib.Data.Prod.Lex

/-! A two-sided admissible order on free words and its multiplicative leading
coefficient. The resulting scalar-twist rigidity removes the generic-matrix
determinant argument from the low-degree intertwiner step of free Bertini. -/
noncomputable section
namespace PolynomialWigner

/-- Free words, additively written, ordered first by length and then lexicographically. -/
def ShortlexWord (k : ℕ) := Additive (FreeMonoid (Fin k))
instance {k : ℕ} : AddMonoid (ShortlexWord k) :=
  inferInstanceAs (AddMonoid (Additive (FreeMonoid (Fin k))))
instance {k : ℕ} : Inhabited (ShortlexWord k) := ⟨0⟩

def shortlexWordList {k : ℕ} (w : ShortlexWord k) : List (Fin k) := w

instance {k : ℕ} : LinearOrder (ShortlexWord k) :=
  LinearOrder.lift' (fun w => toLex ((shortlexWordList w).length, shortlexWordList w))
    (by intro a b h; exact congrArg Prod.snd h)

lemma shortlexWord_lt_iff {k : ℕ} (a b : ShortlexWord k) :
    a<b ↔ List.Shortlex (·<·) (shortlexWordList a) (shortlexWordList b) := by
  change Prod.Lex _ _ _ _ ↔ _
  rw [Prod.lex_def,List.shortlex_def]
  rfl

instance {k : ℕ} : OrderBot (ShortlexWord k) where
  bot := 0
  bot_le w := by
    rcases List.shortlex_nil_or_eq_nil (r:=(·<·)) (shortlexWordList w) with h|h
    · exact (shortlexWord_lt_iff 0 w).mpr h |>.le
    · have hw : w=0 := h
      rw [hw]

private lemma list_lex_append_both_right {α : Type*} {r : α→α→Prop}
    {a b : List α} (h : List.Lex r a b) (hlen : a.length=b.length) (c : List α) :
    List.Lex r (a++c) (b++c) := by
  induction h with
  | nil => simp at hlen
  | cons h ih => exact List.Lex.cons (ih (Nat.succ.inj hlen))
  | rel h => exact List.Lex.rel h

instance {k : ℕ} : AddLeftStrictMono (ShortlexWord k) where
  elim a b c h := by
    exact (shortlexWord_lt_iff _ _).mpr
      ((shortlexWord_lt_iff _ _).mp h |>.append_left (shortlexWordList a))

instance {k : ℕ} : AddRightStrictMono (ShortlexWord k) where
  elim a b c h := by
    apply (shortlexWord_lt_iff _ _).mpr
    rcases List.shortlex_def.mp ((shortlexWord_lt_iff _ _).mp h) with hl|⟨hl,hlex⟩
    · apply List.Shortlex.of_length_lt
      change (shortlexWordList b++shortlexWordList a).length<
        (shortlexWordList c++shortlexWordList a).length
      simpa using Nat.add_lt_add_right hl (shortlexWordList a).length
    · apply List.Shortlex.of_lex
      · change (shortlexWordList b++shortlexWordList a).length=
          (shortlexWordList c++shortlexWordList a).length
        simp [hl]
      · exact list_lex_append_both_right hlex hl (shortlexWordList a)

/-- The literal free algebra written as an additive monoid algebra of shortlex words. -/
def freeShortlexEquiv {k : ℕ} : NCPolynomial k ≃ₐ[ℂ] AddMonoidAlgebra ℂ (ShortlexWord k) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.trans
    (MonoidAlgebra.toAdditiveAlgEquiv ℂ (FreeMonoid (Fin k)))

/-- The coefficient of the largest degree-lexicographic word, zero for the zero polynomial. -/
def freeLeadingCoeff {k : ℕ} (p : NCPolynomial k) : ℂ :=
  AddMonoidAlgebra.leadingCoeff id (freeShortlexEquiv p)

lemma freeLeadingCoeff_ne_zero {k : ℕ} (p : NCPolynomial k) :
    freeLeadingCoeff p≠0 ↔ p≠0 := by
  rw [freeLeadingCoeff,AddMonoidAlgebra.leadingCoeff_ne_zero Function.injective_id]
  exact map_ne_zero_iff freeShortlexEquiv freeShortlexEquiv.injective

lemma freeLeadingCoeff_mul {k : ℕ} (p q : NCPolynomial k) :
    freeLeadingCoeff (p*q)=freeLeadingCoeff p*freeLeadingCoeff q := by
  unfold freeLeadingCoeff
  rw [map_mul,AddMonoidAlgebra.leadingCoeff_mul Function.injective_id (by intros; rfl)]

lemma freeLeadingCoeff_scalar {k : ℕ} (z : ℂ) :
    freeLeadingCoeff (algebraMap ℂ (NCPolynomial k) z)=z := by
  unfold freeLeadingCoeff
  rw [AlgEquiv.commutes]
  exact AddMonoidAlgebra.leadingCoeff_single Function.injective_id 0 z

lemma freeLeadingCoeff_smul {k : ℕ} (z : ℂ) (p : NCPolynomial k) :
    freeLeadingCoeff (z•p)=z*freeLeadingCoeff p := by
  rw [Algebra.smul_def,freeLeadingCoeff_mul,freeLeadingCoeff_scalar]

/-- Two nonzero intertwiners between the same nonzero free polynomials cannot
have different scalar twists. No degree, noncompositeness, matrix evaluation,
or centralizer hypothesis is needed. -/
theorem free_intertwiner_scalar_twist_eq_one {k : ℕ}
    (f g b₁ b₂ : NCPolynomial k) (α : ℂ)
    (hg : g≠0) (hb₁ : b₁≠0) (hb₂ : b₂≠0)
    (h₁ : f*b₁=b₁*g) (h₂ : f*b₂=α•(b₂*g)) : α=1 := by
  have h₁' := congrArg freeLeadingCoeff h₁
  have h₂' := congrArg freeLeadingCoeff h₂
  simp only [freeLeadingCoeff_mul,freeLeadingCoeff_smul] at h₁' h₂'
  have hc₁ := (freeLeadingCoeff_ne_zero b₁).mpr hb₁
  have hc₂ := (freeLeadingCoeff_ne_zero b₂).mpr hb₂
  have hcg := (freeLeadingCoeff_ne_zero g).mpr hg
  have hfg : freeLeadingCoeff f=freeLeadingCoeff g := by
    apply mul_right_cancel₀ hc₁
    simpa only [mul_comm (freeLeadingCoeff b₁)] using h₁'
  rw [hfg] at h₂'
  have ht : 1*(freeLeadingCoeff b₂*freeLeadingCoeff g)=
      α*(freeLeadingCoeff b₂*freeLeadingCoeff g) := by
    simpa only [one_mul,mul_comm (freeLeadingCoeff g)] using h₂'
  exact (mul_right_cancel₀ (mul_ne_zero hc₂ hcg) ht).symm

end PolynomialWigner
