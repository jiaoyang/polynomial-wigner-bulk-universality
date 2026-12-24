import PolynomialWigner_Paper.Weights

noncomputable section
open Matrix PolynomialWigner.SupportedResolventWord
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d N : ℕ} {η C w : ℝ} {n b q : ℕ} {K : InternalMatrix d}
set_option maxHeartbeats 1250000

/-- A list fixed simultaneously for every pair of sites. This uniformity
is needed when summing the third cumulant over off-diagonal entries. -/
def Main (η C : ℝ) (K : InternalMatrix d) (n b : ℕ) (w : ℝ)
    (f : Fin N → Fin N → ℂ) : Prop :=
  ∃ l : List (Cycle (Blocks d N)), l.length ≤ b ∧
    (∀ c ∈ l, c.insertions=n ∧ ∃ v ≤ w, Weights η C c.links v) ∧
    ∀ i j, f i j = (l.map fun c => ntr (cycleMatrix K i j c)).sum

theorem Main.bound {f : Fin N → Fin N → ℂ} (h : Main η C K n b w f)
    (hc : 1 ≤ C) (hw : 0 ≤ w) (i j : Fin N) :
    ‖f i j‖ ≤ b * (dimC d * ((N:ℝ)⁻¹ * ((‖K‖*chainConstant d C)^n*w))) := by
  obtain ⟨l,hl,he,hf⟩ := h
  have hd := dimC_pos (d:=d)
  have hk := chainConstant_pos (d:=d) hc
  rw [hf]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity :
    0 ≤ dimC d * ((N:ℝ)⁻¹ * ((‖K‖*chainConstant d C)^n*w))))
  clear hf hl
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h1,v,h2,h3⟩ := he c List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm
      ((l.length:ℝ)*_)]
    apply (norm_add_le _ _).trans
    apply add_le_add _ (ih (fun a ha => he a (List.mem_cons_of_mem _ ha)))
    apply (ntrCycleBound K i j c hc h3).trans
    rw [h1]
    gcongr

theorem Main.add {f g : Fin N → Fin N → ℂ} {a : ℕ}
    (h : Main η C K n b w f) (h' : Main η C K n a w g) :
    Main η C K n (b+a) w (fun i j => f i j + g i j) := by
  obtain ⟨l,hl,he,hf⟩ := h
  obtain ⟨t,ht,he',hg⟩ := h'
  refine ⟨l++t,by rw [List.length_append];omega,fun c hc =>
    (List.mem_append.mp hc).elim (he c) (he' c),?_⟩
  intro i j
  dsimp only
  rw [hf,hg,List.map_append,List.sum_append]

theorem Main.mono {f : Fin N → Fin N → ℂ} {v : ℝ} {a : ℕ}
    (h : Main η C K n b w f) (hw : w ≤ v) (hb : b ≤ a) :
    Main η C K n a v f := by
  obtain ⟨l,hl,he,hf⟩ := h
  refine ⟨l,hl.trans hb,?_,hf⟩
  intro c hc
  obtain ⟨h1,u,h2,h3⟩ := he c hc
  exact ⟨h1,u,h2.trans hw,h3⟩

def Run.close (G : Bool → Blocks d N) (Y : Blocks d N) (B : InternalMatrix d) (e : Run) :=
  match e.rest with
  | [] => e.mark G Y B false
  | (a,s)::l => wrap G Y B a s ⟨l,e.last⟩

variable (R : Bool → Full d N) (A B : InternalMatrix d)

theorem closeData (h : ∀ s, Point (R s) η C) (e : Run)
    (hn : 0 < e.rest.length) (hq : e.degree ≤ 1) :
    let G := singleBlock R
    let Y := pairBlock R A
    let c := e.close G Y B
    c.insertions = e.rest.length ∧
    Weights η C c.links ((‖A‖/η)^e.degree * ‖B‖ / η) ∧
    ∀ (K : InternalMatrix d) (i j : Fin N),
      ntr (runVal G Y (delta K i j) e * physicalLift B) = ntr (cycleMatrix K i j c) := by
  rcases e with ⟨_|⟨⟨a,s⟩,l⟩,z⟩
  · exact False.elim ((lt_irrefl 0) hn)
  have hd : (Run.mk ((a,s)::l) z).degree = (Run.mk l z).degree + long a := by
    simp only [Run.degree,List.map_cons,List.sum_cons]; omega
  refine ⟨?_,?_,fun K i j => wrapEq _ _ _ _ i j s a ⟨l,z⟩⟩
  · simp [Run.close,wrap,Cycle.insertions,Run.prefix]
  · rw [hd] at hq ⊢
    exact wrapWeight R A h ⟨l,z⟩ B s a hq

def jet (e : SupportedResolventWord) (l : List Bool) (K : InternalMatrix d) (i j : Fin N) :=
  eval (singleBlock R) (pairBlock R A) (delta K i j) (derivatives e l)

theorem listRight {R : Type*} [Ring R] (l : List R) (x : R) :
    l.sum * x = (l.map (· * x)).sum := by
  induction l <;> simp_all [add_mul]

theorem listLeft {R : Type*} [Ring R] (l : List R) (x : R) :
    x * l.sum = (l.map (x * ·)).sum := by
  induction l <;> simp_all [mul_add]

theorem ntrSum (l : List Run) (f : Run → Blocks d N) :
    ntr (l.map f).sum = (l.map fun e => ntr (f e)).sum := by
  induction l with
  | nil => simp [ntr,physicalBlockMean]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,← ih]
    simp [ntr]

theorem jetMain (h : ∀ s, Point (R s) η C) (e : SupportedResolventWord) (he : Homogeneous e 0 q)
    (hq : q ≤ 1) (l : List Bool) (hl : 0 < l.length) (K : InternalMatrix d) :
    Main η C K l.length (termCount e l.length) ((‖A‖/η)^q * ‖B‖ / η)
      (fun i j => ntr (jet R A e l K i j * physicalLift B)) := by
  let t := expand (derivatives e l)
  let close := Run.close (singleBlock R) (pairBlock R A) B
  have ht (a) (ha : a ∈ t) : a.rest.length=l.length ∧ a.degree=q := by
    simpa only [zero_add] using he.iterate l a ha
  refine ⟨t.map close,by rw [List.length_map]; exact termCountBound e l,?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1,h2⟩ := ht a ha
    have hm := closeData R A B h a (h1.symm ▸ hl) (h2.trans_le hq)
    exact ⟨hm.1.trans h1,_,le_rfl,by rw [←h2]; exact hm.2.1⟩
  intro i j
  dsimp only
  rw [jet,expand_eval,listRight,List.map_map,ntrSum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨h1,h2⟩ := ht a ha
  exact (closeData R A B h a (h1.symm ▸ hl) (h2.trans_le hq)).2.2 K i j

theorem pMain (h : ∀ s, Point (R s) η C) (l : List Bool) (K : InternalMatrix d) (s : Bool) :
    Main η C K (l.length+1) (termCount .regular l.length) ((‖A‖/η) * ‖B‖)
      (fun i j => ntr (delta K i j s * jet R A .regular l K i j * physicalLift B)) := by
  let t := expand (derivatives .regular l)
  refine ⟨t.map (Run.mark (singleBlock R) (pairBlock R A) B s),
    by rw [List.length_map]; exact termCountBound _ _,?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1,h2⟩ := homogeneousRegular.iterate l a ha
    refine ⟨by simp [Run.mark,Cycle.insertions,Run.prefix,h1],_,le_rfl,?_⟩
    simpa only [h2,pow_one] using markWeight R A h a B s
  intro i j
  dsimp only
  rw [jet,expand_eval,listLeft,listRight,List.map_map,List.map_map,ntrSum,List.map_map]
  simp only [Function.comp_def,markEq]
  rfl

#print axioms pMain
#print axioms jetMain
end PolynomialWigner.Paper45
