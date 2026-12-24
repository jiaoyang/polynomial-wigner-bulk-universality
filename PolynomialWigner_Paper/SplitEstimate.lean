import PolynomialWigner_Paper.Separate

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k q r : ℕ} {η C M : ℝ} (P : Pencil k d) (A B K : InternalMatrix d)
set_option maxHeartbeats 1300000

def cap (C : ℝ) (K : InternalMatrix d) (e : SupportedResolventWord) (n : ℕ) :=
  ∑ m ∈ Finset.range (n+1), jetCost C K e m

theorem capPos (h : 1 ≤ C) (e : SupportedResolventWord) (n : ℕ) :
    0 ≤ cap C K e n := Finset.sum_nonneg fun _ _ => jetCost_nonneg h _ _ _

theorem capLe (h : 1 ≤ C) (e : SupportedResolventWord) {m n : ℕ} (hm : m ≤ n) :
    jetCost C K e m ≤ cap C K e n :=
  Finset.single_le_sum (f:=jetCost C K e) (fun _ _ => jetCost_nonneg h _ _ _)
    (Finset.mem_range.mpr (by omega))

def splitScale (C M : ℝ) (e f : SupportedResolventWord) (n : ℕ) :=
  dimC d * varianceCost P * cap C K e n * cap C K f n * M

theorem splitScale_nonneg (h : 1 ≤ C) (hm : 0 ≤ M) (e f : SupportedResolventWord) (n : ℕ) :
    0 ≤ splitScale P K C M e f n :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg dimC_pos.le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (capPos K h e n)) (capPos K h f n)) hm

theorem listNormBound {α : Type*} (l : List α) (f : α → ℂ) (b : ℝ)
    (h : ∀ a ∈ l, ‖f a‖ ≤ b) : ‖(l.map f).sum‖ ≤ (l.length:ℝ)*b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((l.length:ℝ)*b)]
    exact (norm_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem x ha))))

theorem splitSumBound (L : PairMatrix d N) (h : ∀ s, Point (invs L s) η C)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (e f : SupportedResolventWord)
    (he : Homogeneous e 0 q) (hf : Homogeneous f 0 r) (hq : q+r=1)
    (l : List Bool) (i j : Fin N) :
    ‖((proper l).map (splitVal P A B (orderedPair K i j) e f L)).sum‖ ≤
      2^(l.length+1) * (splitScale P K C M e f l.length / ((N:ℝ)^2*η^3)) := by
  have hc := (h false).const
  have ht := (h false).pos
  have hm := (norm_nonneg _).trans hb
  have hv : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := dimC_pos (d:=d)
  have hs := splitScale_nonneg P K hc hm e f l.length
  have hn : ((proper l).length:ℝ) ≤ 2^(l.length+1) := by
    exact_mod_cast (show (proper l).length ≤ 2^(l.length+1) by have := properSize l; omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (div_nonneg hs (by positivity)))
  apply listNormBound
  intro a hh
  obtain ⟨hu,hw,hlen⟩ := properData l a hh
  rw [splitVal,orderedValue,orderedValue]
  apply (jetSplit _ A h P B K e f he hf hq _ _ hu hw i j).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he' := capLe K hc e (show a.1.length ≤ l.length by omega)
  have hf' := capLe K hc f (show a.2.length ≤ l.length by omega)
  have h1 := capPos K hc e l.length
  have h2 := capPos K hc f l.length
  have h3 := jetCost_nonneg hc K e a.1.length
  have h4 := jetCost_nonneg hc K f a.2.length
  unfold splitScale
  conv_rhs => rw [← mul_one (_ * cap C K f l.length)]
  gcongr

def splitConstant (C M : ℝ) (n : ℕ) :=
  2^(n+1) * (splitScale P K C M (.single false) .regular n +
    splitScale P K C M .regular (.single true) n)

theorem splitBound (L : PairMatrix d N) (h : ∀ s, Point (invs L s) η C)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (l : List Bool) (i j : Fin N) :
    ‖splitPart P A B L K l i j‖ ≤ splitConstant P K C M l.length / ((N:ℝ)^2*η^3) := by
  exact (norm_add_le _ _).trans ((add_le_add
    (splitSumBound P A B K L h ha hb _ _ (homogeneousSingle false) homogeneousRegular rfl l i j)
    (splitSumBound P A B K L h ha hb _ _ homogeneousRegular (homogeneousSingle true) rfl l i j)
    ).trans_eq (by unfold splitConstant; ring))

#print axioms splitBound
end PolynomialWigner.Paper45
