import PolynomialWigner.NoncrossingWalkPairing

/-! Canonical vertex reconstruction from a noncrossing pairing. Opening
steps create a fresh vertex; closing steps return to the vertex before
their opening partner. -/
noncomputable section
namespace PolynomialWigner
namespace NoncrossingPairing
variable {n : ℕ} (P : NoncrossingPairing n)

/-- The canonical vertex label after j steps. Values outside the word are
irrelevant and set to zero; recursion only follows strictly earlier partners. -/
def vertexNat : ℕ → ℕ
  | 0 => 0
  | i+1 => if hi : i < n then
      if i < (P.mate ⟨i,hi⟩).val then i+1 else vertexNat (P.mate ⟨i,hi⟩).val
    else 0
termination_by j=>j
decreasing_by omega

@[simp] theorem vertexNat_zero : P.vertexNat 0=0 := by rw [vertexNat]

theorem vertexNat_succ_open (i : Fin n) (hi : i.val < (P.mate i).val) :
    P.vertexNat (i.val+1)=i.val+1 := by
  rw [vertexNat]
  simp only [dif_pos i.isLt,hi,↓reduceIte]

theorem vertexNat_succ_close (i : Fin n) (hi : (P.mate i).val < i.val) :
    P.vertexNat (i.val+1)=P.vertexNat (P.mate i).val := by
  rw [vertexNat]
  simp only [dif_pos i.isLt,not_lt.mpr hi.le,↓reduceIte]

theorem vertexNat_le (j : ℕ) : P.vertexNat j ≤ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp
    | succ i =>
      rw [vertexNat]
      split_ifs with hi ho
      · exact le_rfl
      · exact (ih _ (by omega)).trans (by omega)
      · exact Nat.zero_le _

/-- The matching leaves an integer interval invariant. -/
def ClosedInterval (a b : ℕ) : Prop :=
  ∀i : Fin n,a ≤ i.val→i.val < b→a ≤ (P.mate i).val ∧ (P.mate i).val < b

/-- A balanced interval returns to its initial vertex. -/
theorem vertexNat_eq_of_closedInterval (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n)
    (hclosed : P.ClosedInterval a b) : P.vertexNat b=P.vertexNat a := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases heq : b=a
    · rw [heq]
    · have hablt : a < b := by omega
      cases b with
      | zero => omega
      | succ t =>
        let j : Fin n := ⟨t,by omega⟩
        have hjval : j.val=t := rfl
        obtain ⟨hpa,hpb⟩ := hclosed j (by dsimp [j]; omega) (by simp [j])
        have hpne : (P.mate j).val≠t := fun he=>P.no_fixed j (Fin.ext he)
        have hpt : (P.mate j).val < t := by omega
        have hsmall : P.ClosedInterval a (P.mate j).val := by
          intro i hai hip
          obtain ⟨hmia,hmib⟩ := hclosed i hai (by omega)
          refine ⟨hmia,?_⟩
          apply lt_of_not_ge
          intro hpm
          have hneq : (P.mate j).val≠(P.mate i).val := by
            intro he
            have hij := P.involutive.injective (Fin.ext he)
            subst i
            omega
          have hpm' : (P.mate j).val < (P.mate i).val := lt_of_le_of_ne hpm hneq
          have hmit : (P.mate i).val < t := by
            have hne : (P.mate i).val≠t := by
              intro he
              have hij : P.mate i=j := Fin.ext he
              have hi : i=P.mate j := (P.involutive i).symm.trans (congrArg P.mate hij)
              rw [hi] at hip
              omega
            omega
          exact P.noncrossing i (P.mate j) hip hpm'
            (by simpa only [P.involutive j,hjval] using hmit)
        have hv := P.vertexNat_succ_close j hpt
        change P.vertexNat (t+1)=P.vertexNat (P.mate j).val at hv
        exact hv.trans (ih _ (by omega) a hpa (by omega) hsmall)

/-- The interval strictly inside a paired opening and closing is balanced. -/
theorem closedInterval_inside (i : Fin n) (hi : i.val < (P.mate i).val) :
    P.ClosedInterval (i.val+1) (P.mate i).val := by
  intro j hij hjp
  have hij' : i.val < j.val := by omega
  have hmi_ne : (P.mate j).val≠i.val := by
    intro he
    have hj : j=P.mate i := (P.involutive j).symm.trans (congrArg P.mate (Fin.ext he))
    rw [hj] at hjp
    omega
  have hmp_ne : (P.mate j).val≠(P.mate i).val := by
    intro he
    have hj : j=i := P.involutive.injective (Fin.ext he)
    subst j
    omega
  have hup : (P.mate j).val < (P.mate i).val := by
    by_contra hn
    have hh : (P.mate i).val < (P.mate j).val := by omega
    exact P.noncrossing i j hij' hjp hh
  have hlo : i.val < (P.mate j).val := by
    by_contra hn
    have hh : (P.mate j).val < i.val := by omega
    exact P.noncrossing (P.mate j) i hh
      (by simpa only [P.involutive j] using hij')
      (by simpa only [P.involutive j] using hjp)
  exact ⟨by omega,hup⟩

/-- Just before closing a pair, the canonical vertex is exactly the vertex
created by that pair. -/
theorem vertexNat_at_close (i : Fin n) (hi : i.val < (P.mate i).val) :
    P.vertexNat (P.mate i).val=i.val+1 := by
  rw [P.vertexNat_eq_of_closedInterval (i.val+1) (P.mate i).val
    (by omega) (P.mate i).isLt.le (P.closedInterval_inside i hi),P.vertexNat_succ_open i hi]

/-- The reconstructed walk closes at its root. -/
theorem vertexNat_end : P.vertexNat n=0 := by
  rw [P.vertexNat_eq_of_closedInterval 0 n (Nat.zero_le _) le_rfl
    (fun i _ _=>⟨Nat.zero_le _,(P.mate i).isLt⟩),P.vertexNat_zero]


/-- Positions which open a pair. -/
def openingSteps : Finset (Fin n) := Finset.univ.filter (fun i=>i.val < (P.mate i).val)

/-- There are exactly half as many openings as positions. -/
theorem twice_card_openingSteps : 2*P.openingSteps.card=n := by
  let closing := Finset.univ.filter (fun i : Fin n=>(P.mate i).val < i.val)
  have hbij : P.openingSteps.card=closing.card := by
    apply Finset.card_bij (fun i _=>P.mate i)
    · intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      simpa only [closing,Finset.mem_filter,Finset.mem_univ,true_and,P.involutive i] using hh
    · intro i _ j _ he
      exact P.involutive.injective he
    · intro j hj
      refine ⟨P.mate j,?_,P.involutive j⟩
      have hh := (Finset.mem_filter.mp hj).2
      simpa only [openingSteps,Finset.mem_filter,Finset.mem_univ,true_and,P.involutive j] using hh
  have hu : P.openingSteps ∪ closing=Finset.univ := by
    ext i
    simp only [Finset.mem_union,openingSteps,closing,Finset.mem_filter,Finset.mem_univ,true_and,
      iff_true]
    exact lt_or_gt_of_ne (fun he=>P.no_fixed i (Fin.ext he.symm))
  have hd : Disjoint P.openingSteps closing := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (lt_asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have hcard := Finset.card_union_of_disjoint hd
  rw [hu,Finset.card_univ,Fintype.card_fin,← hbij] at hcard
  omega

/-- The canonical vertex set is the root and one label for every opening. -/
def vertexLabels : Finset (Fin (n+1)) := insert 0 (P.openingSteps.image Fin.succ)

theorem card_vertexLabels : P.vertexLabels.card=P.openingSteps.card+1 := by
  have hzero : (0:Fin (n+1))∉P.openingSteps.image Fin.succ := by simp
  rw [vertexLabels,Finset.card_insert_of_not_mem hzero,
    Finset.card_image_of_injective _ (Fin.succ_injective n)]

theorem vertexNat_eq_root_or_opening (j : ℕ) :
    P.vertexNat j=0 ∨ ∃i∈P.openingSteps,P.vertexNat j=i.val+1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp
    | succ t =>
      rw [vertexNat]
      split_ifs with ht ho
      · exact Or.inr ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,rfl⟩
      · exact ih _ (by omega)
      · exact Or.inl rfl

/-- The canonical walk on its finite abstract vertex set. -/
def vertex (j : Fin (n+1)) : ↥P.vertexLabels :=
  ⟨⟨P.vertexNat j.val,(P.vertexNat_le j.val).trans_lt j.isLt⟩,by
    rcases P.vertexNat_eq_root_or_opening j.val with h | ⟨i,hi,h⟩
    · apply Finset.mem_insert.mpr
      exact Or.inl (Fin.ext h)
    · apply Finset.mem_insert.mpr
      right
      exact Finset.mem_image.mpr ⟨i,hi,Fin.ext h.symm⟩⟩

@[simp] theorem vertex_val (j : Fin (n+1)) : (P.vertex j).val.val=P.vertexNat j.val := rfl

/-- Every abstract vertex is visited; there are no unused labels. -/
theorem vertex_surjective : Function.Surjective P.vertex := by
  intro v
  refine ⟨v.val,?_⟩
  apply Subtype.ext
  apply Fin.ext
  change P.vertexNat v.val.val=v.val.val
  have hv := v.property
  change v.val∈insert 0 (P.openingSteps.image Fin.succ) at hv
  rw [Finset.mem_insert] at hv
  rcases hv with h | h
  · rw [h]
    exact P.vertexNat_zero
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact P.vertexNat_succ_open i (Finset.mem_filter.mp hi).2

/-- The canonical walk is closed. -/
theorem vertex_closed : P.vertex 0=P.vertex (Fin.last n) := by
  apply Subtype.ext
  apply Fin.ext
  change P.vertexNat 0=P.vertexNat n
  rw [P.vertexNat_zero,P.vertexNat_end]

/-- Matched canonical steps reverse their endpoints. -/
theorem vertex_pair_reversed (i : Fin n) :
    P.vertex (P.mate i).castSucc=P.vertex i.succ ∧
      P.vertex (P.mate i).succ=P.vertex i.castSucc := by
  have hne : i.val≠(P.mate i).val := fun he=>P.no_fixed i (Fin.ext he.symm)
  rcases lt_or_gt_of_ne hne with ho | hc
  · constructor
    · apply Subtype.ext; apply Fin.ext
      change P.vertexNat (P.mate i).val=P.vertexNat (i.val+1)
      rw [P.vertexNat_at_close i ho,P.vertexNat_succ_open i ho]
    · apply Subtype.ext; apply Fin.ext
      change P.vertexNat ((P.mate i).val+1)=P.vertexNat i.val
      rw [P.vertexNat_succ_close (P.mate i) (by simpa only [P.involutive i] using ho),P.involutive i]
  · constructor
    · apply Subtype.ext; apply Fin.ext
      change P.vertexNat (P.mate i).val=P.vertexNat (i.val+1)
      exact (P.vertexNat_succ_close i hc).symm
    · apply Subtype.ext; apply Fin.ext
      change P.vertexNat ((P.mate i).val+1)=P.vertexNat i.val
      have ho' : (P.mate i).val < (P.mate (P.mate i)).val := by
        simpa only [P.involutive i] using hc
      rw [P.vertexNat_succ_open (P.mate i) ho']
      have hh := P.vertexNat_at_close (P.mate i) ho'
      rw [P.involutive i] at hh
      exact hh.symm

end NoncrossingPairing
end PolynomialWigner
