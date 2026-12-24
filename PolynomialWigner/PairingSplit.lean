import PolynomialWigner.PairingVertex

/-! Restriction and reconstruction of genuine noncrossing pairings by the
pair containing their first position. -/
noncomputable section
namespace PolynomialWigner
namespace NoncrossingPairing
set_option maxHeartbeats 800000

/-- Restrict a matching to a consecutive interval which it preserves. -/
def restrict {n : ℕ} (P : NoncrossingPairing n) (a l : ℕ) (hb : a+l≤n)
    (hc : P.ClosedInterval a (a+l)) : NoncrossingPairing l where
  mate i := ⟨(P.mate ⟨a+i.val,by omega⟩).val-a,by
    have hh := hc ⟨a+i.val,by omega⟩ (by simp) (by simp)
    omega⟩
  involutive i := by
    apply Fin.ext
    have hi := hc ⟨a+i.val,by omega⟩ (by simp) (by simp)
    have he : (⟨a+((P.mate ⟨a+i.val,by omega⟩).val-a),by omega⟩ : Fin n)=P.mate ⟨a+i.val,by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    change (P.mate ⟨a+((P.mate ⟨a+i.val,by omega⟩).val-a),by omega⟩).val-a=i.val
    rw [he,P.involutive]
    simp only [Fin.val_mk]
    omega
  no_fixed i := by
    intro he
    have hv := congrArg Fin.val he
    have hi := hc ⟨a+i.val,by omega⟩ (by simp) (by simp)
    apply P.no_fixed ⟨a+i.val,by omega⟩
    apply Fin.ext
    simp only [Fin.val_mk] at hv ⊢
    omega
  noncrossing i j hij hjp hpp := by
    have hi := hc ⟨a+i.val,by omega⟩ (by simp) (by simp)
    have hj := hc ⟨a+j.val,by omega⟩ (by simp) (by simp)
    exact P.noncrossing ⟨a+i.val,by omega⟩ ⟨a+j.val,by omega⟩ (by simp only [Fin.val_mk]; omega)
      (by simp only [Fin.val_mk] at *; omega) (by simp only [Fin.val_mk] at *; omega)

@[simp] theorem restrict_mate_val {n : ℕ} (P : NoncrossingPairing n) (a l : ℕ)
    (hb : a+l≤n) (hc : P.ClosedInterval a (a+l)) (i : Fin l) :
    ((P.restrict a l hb hc).mate i).val=(P.mate ⟨a+i.val,by omega⟩).val-a := rfl

/-- Glue two pairings inside and after a new first pair. -/
def joinMate {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b)
    (i : Fin (a+b+2)) : Fin (a+b+2) :=
  if h0 : i.val=0 then ⟨a+1,by omega⟩
  else if hp : i.val=a+1 then 0
  else if hi : i.val<a+1 then ⟨(P.mate ⟨i.val-1,by omega⟩).val+1,by
    have hh := (P.mate ⟨i.val-1,by omega⟩).isLt
    omega⟩
  else ⟨(Q.mate ⟨i.val-(a+2),by omega⟩).val+(a+2),by
    have hh := (Q.mate ⟨i.val-(a+2),by omega⟩).isLt
    omega⟩

@[simp] theorem joinMate_zero {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b) :
    (joinMate P Q 0).val=a+1 := by simp [joinMate]

theorem joinMate_close {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b) :
    joinMate P Q ⟨a+1,by omega⟩=0 := by simp [joinMate]

theorem joinMate_inside {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b)
    (i : Fin a) :
    (joinMate P Q ⟨i.val+1,by omega⟩).val=(P.mate i).val+1 := by
  simp only [joinMate,Fin.val_mk,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte]
  have hn : i.val+1≠a+1 := by omega
  simp only [hn,↓reduceDIte,show i.val+1<a+1 by omega,Nat.add_sub_cancel]

theorem joinMate_outside {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b)
    (i : Fin b) :
    (joinMate P Q ⟨i.val+(a+2),by omega⟩).val=(Q.mate i).val+(a+2) := by
  have h0 : i.val+(a+2)≠0 := by omega
  have hp : i.val+(a+2)≠a+1 := by omega
  have hi : ¬ i.val+(a+2)<a+1 := by omega
  simp only [joinMate,Fin.val_mk,h0,hp,hi,↓reduceDIte,Nat.add_sub_cancel]

/-- The new outer pair and the two disjoint ordered intervals do not cross. -/
def join {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b) :
    NoncrossingPairing (a+b+2) where
  mate := joinMate P Q
  involutive i := by
    by_cases h0 : i.val=0
    · have hi : i=0 := Fin.ext h0
      subst i
      apply Fin.ext
      have he : joinMate P Q 0=⟨a+1,by omega⟩ := Fin.ext (joinMate_zero P Q)
      rw [he,joinMate_close]
    · by_cases hp : i.val=a+1
      · have hi : i=⟨a+1,by omega⟩ := Fin.ext hp
        apply Fin.ext
        simp only [hi,joinMate_close,joinMate_zero,Fin.val_mk]
      · by_cases hin : i.val<a+1
        · let j : Fin a := ⟨i.val-1,by omega⟩
          have hi : i=⟨j.val+1,by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hj : joinMate P Q i=⟨(P.mate j).val+1,by have hh := (P.mate j).isLt; omega⟩ := by
            apply Fin.ext
            change (joinMate P Q i).val=(P.mate j).val+1
            rw [hi,joinMate_inside]
          apply Fin.ext
          rw [hj,joinMate_inside,P.involutive]
          dsimp [j]
          omega
        · let j : Fin b := ⟨i.val-(a+2),by omega⟩
          have hi : i=⟨j.val+(a+2),by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hj : joinMate P Q i=⟨(Q.mate j).val+(a+2),by have hh := (Q.mate j).isLt; omega⟩ := by
            apply Fin.ext
            change (joinMate P Q i).val=(Q.mate j).val+(a+2)
            rw [hi,joinMate_outside]
          apply Fin.ext
          rw [hj,joinMate_outside,Q.involutive]
          dsimp [j]
          omega
  no_fixed i := by
    intro he
    have hv := congrArg Fin.val he
    by_cases h0 : i.val=0
    · have hi : i=0 := Fin.ext h0
      rw [hi,joinMate_zero] at hv
      simp only [Fin.val_zero] at hv
      omega
    · by_cases hp : i.val=a+1
      · have hi : i=⟨a+1,by omega⟩ := Fin.ext hp
        rw [hi,joinMate_close] at hv
        simp only [Fin.val_zero,Fin.val_mk] at hv
        omega
      · by_cases hin : i.val<a+1
        · let j : Fin a := ⟨i.val-1,by omega⟩
          have hi : i=⟨j.val+1,by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi,joinMate_inside] at hv
          exact P.no_fixed j (Fin.ext (by simpa only [Fin.val_mk,Nat.add_right_cancel_iff] using hv))
        · let j : Fin b := ⟨i.val-(a+2),by omega⟩
          have hi : i=⟨j.val+(a+2),by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi,joinMate_outside] at hv
          exact Q.no_fixed j (Fin.ext (by simpa only [Fin.val_mk,Nat.add_right_cancel_iff] using hv))
  noncrossing i j hij hjp hpp := by
    by_cases h0 : i.val=0
    · have hi : i=0 := Fin.ext h0
      rw [hi,joinMate_zero] at hjp hpp
      let t : Fin a := ⟨j.val-1,by omega⟩
      have hj : j=⟨t.val+1,by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [hj,joinMate_inside] at hpp
      have hh := (P.mate t).isLt
      omega
    · by_cases hp : i.val=a+1
      · have hi : i=⟨a+1,by omega⟩ := Fin.ext hp
        rw [hi,joinMate_close] at hjp
        simp only [Fin.val_zero] at hjp
        omega
      · by_cases hin : i.val<a+1
        · let s : Fin a := ⟨i.val-1,by omega⟩
          have hi : i=⟨s.val+1,by omega⟩ := Fin.ext (by dsimp [s]; omega)
          rw [hi,joinMate_inside] at hjp hpp
          have hs := (P.mate s).isLt
          let t : Fin a := ⟨j.val-1,by omega⟩
          have hj : j=⟨t.val+1,by omega⟩ := Fin.ext (by dsimp [t]; omega)
          rw [hj,joinMate_inside] at hpp
          exact P.noncrossing s t (by dsimp [s,t]; omega) (by dsimp [t]; omega) (by omega)
        · let s : Fin b := ⟨i.val-(a+2),by omega⟩
          let t : Fin b := ⟨j.val-(a+2),by omega⟩
          have hi : i=⟨s.val+(a+2),by omega⟩ := Fin.ext (by dsimp [s]; omega)
          have hj : j=⟨t.val+(a+2),by omega⟩ := Fin.ext (by dsimp [t]; omega)
          rw [hi,joinMate_outside] at hjp hpp
          rw [hj,joinMate_outside] at hpp
          exact Q.noncrossing s t (by dsimp [s,t]; omega) (by dsimp [t]; omega) (by omega)

/-- The interval following the first pair is invariant. -/
theorem closedInterval_after_first {a b : ℕ} (P : NoncrossingPairing (a+b+2))
    (hp : (P.mate 0).val=a+1) : P.ClosedInterval (a+2) (a+2+b) := by
  intro i hlo _
  refine ⟨?_,by have hh := (P.mate i).isLt; omega⟩
  by_contra hn
  have h0 : (P.mate i).val≠0 := by
    intro he
    have hi : i=P.mate 0 := (P.involutive i).symm.trans (congrArg P.mate (Fin.ext he))
    rw [hi,hp] at hlo
    omega
  have hclose : (P.mate i).val≠a+1 := by
    intro he
    have hi : i=0 := P.involutive.injective (Fin.ext (he.trans hp.symm))
    rw [hi] at hlo
    simp only [Fin.val_zero] at hlo
    omega
  exact P.noncrossing 0 (P.mate i) (by simp only [Fin.val_zero]; omega)
    (by rw [hp]; omega) (by rw [hp,P.involutive]; omega)

/-- The inside matching after deleting the first pair. -/
def inside {a b : ℕ} (P : NoncrossingPairing (a+b+2))
    (hp : (P.mate 0).val=a+1) : NoncrossingPairing a :=
  P.restrict 1 a (by omega) (by
    have h := P.closedInterval_inside 0 (by rw [hp]; simp)
    simpa only [Fin.val_zero,Nat.zero_add,hp,Nat.add_comm] using h)

/-- The outside matching after deleting the first pair. -/
def outside {a b : ℕ} (P : NoncrossingPairing (a+b+2))
    (hp : (P.mate 0).val=a+1) : NoncrossingPairing b :=
  P.restrict (a+2) b (by omega) (P.closedInterval_after_first hp)

@[simp] theorem inside_join {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b) :
    (P.join Q).inside (joinMate_zero P Q)=P := by
  apply NoncrossingPairing.ext
  funext i
  apply Fin.ext
  change (joinMate P Q ⟨1+i.val,by omega⟩).val-1=(P.mate i).val
  have he : (⟨1+i.val,by omega⟩ : Fin (a+b+2))=⟨i.val+1,by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
  rw [he,joinMate_inside,Nat.add_sub_cancel]

@[simp] theorem outside_join {a b : ℕ} (P : NoncrossingPairing a) (Q : NoncrossingPairing b) :
    (P.join Q).outside (joinMate_zero P Q)=Q := by
  apply NoncrossingPairing.ext
  funext i
  apply Fin.ext
  change (joinMate P Q ⟨a+2+i.val,by omega⟩).val-(a+2)=(Q.mate i).val
  have he : (⟨a+2+i.val,by omega⟩ : Fin (a+b+2))=⟨i.val+(a+2),by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
  rw [he,joinMate_outside,Nat.add_sub_cancel]

/-- Splitting and rejoining reproduces every partner, not just its count. -/
theorem join_inside_outside {a b : ℕ} (P : NoncrossingPairing (a+b+2))
    (hp : (P.mate 0).val=a+1) : (P.inside hp).join (P.outside hp)=P := by
  apply NoncrossingPairing.ext
  funext i
  apply Fin.ext
  change (joinMate (P.inside hp) (P.outside hp) i).val=(P.mate i).val
  by_cases h0 : i.val=0
  · have hi : i=0 := Fin.ext h0
    rw [hi,joinMate_zero,hp]
  · by_cases hc : i.val=a+1
    · have hi : i=P.mate 0 := Fin.ext (hc.trans hp.symm)
      have hi' : i=⟨a+1,by omega⟩ := Fin.ext hc
      conv_lhs => rw [hi',joinMate_close]
      rw [hi,P.involutive]
    · by_cases hin : i.val<a+1
      · let j : Fin a := ⟨i.val-1,by omega⟩
        have hi : i=⟨j.val+1,by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have he : (⟨1+j.val,by omega⟩ : Fin (a+b+2))=i := Fin.ext (by dsimp [j]; omega)
        have hb := P.closedInterval_inside 0 (by rw [hp]; simp)
        have hl := (hb i (by simp only [Fin.val_zero]; omega) (by rw [hp]; omega)).1
        conv_lhs => rw [hi,joinMate_inside]
        change ((P.mate ⟨1+j.val,by omega⟩).val-1)+1=(P.mate i).val
        rw [he]
        simp only [Fin.val_zero] at hl
        omega
      · let j : Fin b := ⟨i.val-(a+2),by omega⟩
        have hi : i=⟨j.val+(a+2),by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have he : (⟨a+2+j.val,by omega⟩ : Fin (a+b+2))=i := Fin.ext (by dsimp [j]; omega)
        have hl := (P.closedInterval_after_first hp i (by omega) (by omega)).1
        conv_lhs => rw [hi,joinMate_outside]
        change ((P.mate ⟨a+2+j.val,by omega⟩).val-(a+2))+(a+2)=(P.mate i).val
        rw [he]
        omega

/-- Pairings whose first partner is prescribed are exactly a pair of
independent inside and outside noncrossing pairings. -/
def firstPairEquiv (a b : ℕ) :
    {P : NoncrossingPairing (a+b+2) // (P.mate 0).val=a+1} ≃
      NoncrossingPairing a × NoncrossingPairing b where
  toFun P := (P.val.inside P.property,P.val.outside P.property)
  invFun Q := ⟨Q.1.join Q.2,joinMate_zero Q.1 Q.2⟩
  left_inv P := Subtype.ext (P.val.join_inside_outside P.property)
  right_inv Q := Prod.ext (inside_join Q.1 Q.2) (outside_join Q.1 Q.2)

end NoncrossingPairing
end PolynomialWigner
