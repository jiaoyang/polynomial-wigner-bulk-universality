import PolynomialWigner.PairingSplit

/-! Color compatibility and the genuine finite first-pair decomposition. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace NoncrossingPairing
variable {α : Type*}
set_option maxHeartbeats 800000

/-- Matchings which join only positions bearing the same color. -/
def Colored {n : ℕ} (c : Fin n → α) := {P : NoncrossingPairing n // ∀i,c (P.mate i)=c i}

instance {n : ℕ} (c : Fin n → α) : Finite (Colored c) := inferInstanceAs (Finite {P : NoncrossingPairing n // ∀i,c (P.mate i)=c i})
noncomputable instance {n : ℕ} (c : Fin n → α) : Fintype (Colored c) := Fintype.ofFinite _

/-- Colors on the interval strictly inside the first pair. -/
def insideColors {a b : ℕ} (c : Fin (a+b+2) → α) (i : Fin a) : α := c ⟨i.val+1,by omega⟩
/-- Colors on the interval following the first pair. -/
def outsideColors {a b : ℕ} (c : Fin (a+b+2) → α) (i : Fin b) : α := c ⟨i.val+(a+2),by omega⟩

 theorem join_compatible_iff {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b)
    (c : Fin (a+b+2) → α) :
    (∀i,c ((P.join Q).mate i)=c i) ↔
      c ⟨a+1,by omega⟩=c 0 ∧
      (∀i,insideColors c (P.mate i)=insideColors c i) ∧
      (∀i,outsideColors c (Q.mate i)=outsideColors c i) := by
  have hzero : (P.join Q).mate 0=⟨a+1,by omega⟩ := Fin.ext (joinMate_zero P Q)
  have hin (i : Fin a) : (P.join Q).mate ⟨i.val+1,by omega⟩=⟨(P.mate i).val+1,by have hh := (P.mate i).isLt; omega⟩ :=
    Fin.ext (joinMate_inside P Q i)
  have hout (i : Fin b) : (P.join Q).mate ⟨i.val+(a+2),by omega⟩=⟨(Q.mate i).val+(a+2),by have hh := (Q.mate i).isLt; omega⟩ :=
    Fin.ext (joinMate_outside P Q i)
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa only [hzero] using h 0
    · intro i
      simpa only [hin,insideColors] using h ⟨i.val+1,by omega⟩
    · intro i
      simpa only [hout,outsideColors] using h ⟨i.val+(a+2),by omega⟩
  · rintro ⟨hroot,hP,hQ⟩ i
    by_cases h0 : i.val=0
    · have hi : i=0 := Fin.ext h0
      rw [hi,hzero]
      exact hroot
    · by_cases hp : i.val=a+1
      · have hi : i=⟨a+1,by omega⟩ := Fin.ext hp
        have he : (P.join Q).mate i=0 := by simpa only [join,hi] using joinMate_close P Q
        rw [he]
        simpa only [hi] using hroot.symm
      · by_cases hh : i.val<a+1
        · let j : Fin a := ⟨i.val-1,by omega⟩
          have hi : i=⟨j.val+1,by omega⟩ := Fin.ext (by dsimp [j]; omega)
          simpa only [hi,hin,insideColors] using hP j
        · let j : Fin b := ⟨i.val-(a+2),by omega⟩
          have hi : i=⟨j.val+(a+2),by omega⟩ := Fin.ext (by dsimp [j]; omega)
          simpa only [hi,hout,outsideColors] using hQ j

/-- The first-pair equivalence preserves and reflects every color condition. -/
def firstColoredEquiv {a b : ℕ} (c : Fin (a+b+2) → α)
    (hroot : c ⟨a+1,by omega⟩=c 0) :
    {P : Colored c // (P.val.mate 0).val=a+1} ≃
      Colored (insideColors c) × Colored (outsideColors c) where
  toFun P := by
    have hc : ∀i,c (((P.val.val.inside P.property).join (P.val.val.outside P.property)).mate i)=c i := by
      rw [P.val.val.join_inside_outside P.property]
      exact P.val.property
    have hh := (join_compatible_iff _ _ c).mp hc
    exact (⟨P.val.val.inside P.property,hh.2.1⟩,⟨P.val.val.outside P.property,hh.2.2⟩)
  invFun Q := ⟨⟨Q.1.val.join Q.2.val,(join_compatible_iff _ _ c).mpr ⟨hroot,Q.1.property,Q.2.property⟩⟩,
    joinMate_zero Q.1.val Q.2.val⟩
  left_inv P := Subtype.ext (Subtype.ext (P.val.val.join_inside_outside P.property))
  right_inv Q := Prod.ext (Subtype.ext (inside_join Q.1.val Q.2.val))
    (Subtype.ext (outside_join Q.1.val Q.2.val))

/-- An incompatible first pair has no colored matching. -/
theorem firstColored_isEmpty {a b : ℕ} (c : Fin (a+b+2) → α)
    (hroot : c ⟨a+1,by omega⟩≠c 0) :
    IsEmpty {P : Colored c // (P.val.mate 0).val=a+1} := by
  refine ⟨?_⟩
  intro P
  apply hroot
  have hi : P.val.val.mate 0=⟨a+1,by omega⟩ := Fin.ext P.property
  simpa only [hi] using P.val.property 0

/-- The exact number of compatible matchings with a fixed first partner. -/
theorem card_firstColored [DecidableEq α] {a b : ℕ} (c : Fin (a+b+2) → α) :
    Fintype.card {P : Colored c // (P.val.mate 0).val=a+1}=
      if c ⟨a+1,by omega⟩=c 0 then Fintype.card (Colored (insideColors c))*Fintype.card (Colored (outsideColors c)) else 0 := by
  classical
  split_ifs with h
  · simpa only [Fintype.card_prod] using Fintype.card_congr (firstColoredEquiv c h)
  · letI := firstColored_isEmpty c h
    exact Fintype.card_of_isEmpty

end NoncrossingPairing
end PolynomialWigner
