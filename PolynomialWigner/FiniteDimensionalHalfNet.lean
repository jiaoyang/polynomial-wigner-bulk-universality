import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Order.SuccPred.Archimedean

/-! A dimension-explicit half-net of the real unit ball. The cardinality is
proved by the disjoint-ball volume bound, and maximality gives coverage. -/
noncomputable section
namespace PolynomialWigner
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem card_le_of_half_separated (s : Finset E)
    (hs : ∀x∈s,‖x‖ ≤ 1)
    (hsep : ∀x∈s,∀y∈s,x≠y → (1/2:ℝ) ≤ ‖x-y‖) :
    s.card ≤ 5^(Module.finrank ℝ E) := by
  classical
  have hi : Function.Injective (fun x : E => (2:ℝ) • x) :=
    smul_right_injective _ (by norm_num)
  have hb := Besicovitch.card_le_of_separated (s.image (fun x => (2:ℝ) • x))
    (by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
      rw [norm_smul]
      norm_num
      linarith [hs x hx])
    (by
      intro c hc d hd hcd
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
      have hxy : x≠y := fun he => hcd (congrArg (fun x : E => (2:ℝ) • x) he)
      rw [←smul_sub,norm_smul]
      norm_num
      linarith [hsep x hx y hy hxy])
  simpa only [Finset.card_image_of_injective _ hi] using hb

theorem exists_finite_half_net (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃s : Finset E,s.card ≤ 5^(Module.finrank ℝ E) ∧
      (∀y∈s,‖y‖ ≤ 1) ∧ ∀x : E,‖x‖ ≤ 1 → ∃y∈s,‖x-y‖ ≤ (1/2:ℝ) := by
  classical
  let P : Finset E → Prop := fun s => (∀x∈s,‖x‖ ≤ 1) ∧
    ∀x∈s,∀y∈s,x≠y → (1/2:ℝ) ≤ ‖x-y‖
  let A : Set ℕ := {n | ∃s : Finset E,s.card=n ∧ P s}
  have hb : BddAbove A := by
    refine ⟨5^(Module.finrank ℝ E),?_⟩
    rintro n ⟨s,rfl,hs⟩
    exact card_le_of_half_separated s hs.1 hs.2
  have ha : A.Nonempty := ⟨0,∅,by simp,by simp [P]⟩
  obtain ⟨n,hn,hmax⟩ := hb.exists_isGreatest_of_nonempty ha
  obtain ⟨s,hsn,hs⟩ := hn
  refine ⟨s,card_le_of_half_separated s hs.1 hs.2,hs.1,?_⟩
  intro x hx
  by_contra! hfail
  have hxs : x∉s := by
    intro hh
    have hh' := hfail x hh
    simp only [sub_self,norm_zero] at hh'
    linarith
  have hins : P (insert x s) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs.1 y hy
    · intro y hy z hz hyz
      by_cases hyx : y=x
      · subst y
        have hz' : z∈s := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hyz)
        exact (hfail z hz').le
      · have hy' : y∈s := (Finset.mem_insert.mp hy).resolve_left hyx
        by_cases hzx : z=x
        · subst z
          rw [norm_sub_rev]
          exact (hfail y hy').le
        · have hz' : z∈s := (Finset.mem_insert.mp hz).resolve_left hzx
          exact hs.2 y hy' z hz' hyz
  have hle := hmax (show (insert x s).card ∈ A from ⟨insert x s,rfl,hins⟩)
  rw [Finset.card_insert_of_not_mem hxs,hsn] at hle
  omega

end PolynomialWigner
