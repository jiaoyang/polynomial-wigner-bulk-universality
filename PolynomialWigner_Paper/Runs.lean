import PolynomialWigner.SupportedResolventJets
import PolynomialWigner_Paper.Parity

/-! Expansion of a supported word into noncommutative monomials. A long atom
stands for R₁ A R₂. Degree records the exact number of directions and long atoms
in each summand, independently of all dimensions, coefficients and sites. -/
namespace PolynomialWigner.Paper45
open SupportedResolventWord

abbrev Atom := Option Bool

structure Run where
  rest : List (Atom × Bool)
  last : Atom

def long : Atom → ℕ
  | none => 1
  | some _ => 0

def Run.degree (e : Run) := (e.rest.map (fun a => long a.1)).sum + long e.last
def Run.concat (e : Run) (s : Bool) (f : Run) : Run :=
  ⟨e.rest ++ (e.last,s)::f.rest,f.last⟩

def expand : SupportedResolventWord → List Run
  | .zero => []
  | .single s => [⟨[],some s⟩]
  | .regular => [⟨[],none⟩]
  | .add e f => expand e ++ expand f
  | .join s e f => (expand e).flatMap fun a => (expand f).map (a.concat s)

section Eval
variable {R : Type*} [Ring R] (G : Bool → R) (Y : R) (U : Bool → R)

def atom : Atom → R
  | none => Y
  | some s => G s

def runVal (e : Run) : R :=
  (e.rest.map (fun a => atom G Y a.1 * U a.2)).prod * atom G Y e.last

theorem runVal_concat (e f : Run) (s : Bool) :
    runVal G Y U (e.concat s f) = runVal G Y U e * U s * runVal G Y U f := by
  simp only [runVal,Run.concat,List.map_append,List.map_cons,List.prod_append,List.prod_cons,mul_assoc]

theorem expand_eval (e : SupportedResolventWord) :
    eval G Y U e = ((expand e).map (runVal G Y U)).sum := by
  induction e with
  | zero => rfl
  | single s => simp [eval,expand,runVal,atom]
  | regular => simp [eval,expand,runVal,atom]
  | add a b ha hb => simp [eval,expand,ha,hb]
  | join s a b ha hb =>
    rw [eval,ha,hb,expand]
    generalize expand a = l
    generalize expand b = t
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
        add_mul,ih]
      congr 1
      clear ih
      induction t with
      | nil => simp
      | cons y t ht => simp only [List.map_cons,List.sum_cons,mul_add,runVal_concat]; rw [ht]
end Eval

def Homogeneous (e : SupportedResolventWord) (n q : ℕ) : Prop :=
  ∀ a ∈ expand e, a.rest.length = n ∧ a.degree = q

theorem homogeneousAdd {e f : SupportedResolventWord} {n q : ℕ}
    (h : Homogeneous e n q) (g : Homogeneous f n q) : Homogeneous (.add e f) n q := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (g a)

theorem homogeneousJoin {e f : SupportedResolventWord} {n m q r : ℕ} (s : Bool)
    (h : Homogeneous e n q) (g : Homogeneous f m r) :
    Homogeneous (.join s e f) (n+1+m) (q+r) := by
  intro a ha
  obtain ⟨x,hx,hf⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
  obtain ⟨h1,h2⟩ := h x hx
  obtain ⟨h3,h4⟩ := g y hy
  simp only [Run.concat,Run.degree,List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons] at *
  constructor <;> omega

theorem homogeneousSingle (s : Bool) : Homogeneous (.single s) 0 0 := by
  simp [Homogeneous,expand,Run.degree,long]

theorem homogeneousRegular : Homogeneous .regular 0 1 := by
  simp [Homogeneous,expand,Run.degree,long]

theorem concatDegrees (x y : Run) (s : Bool) :
    (x.concat s y).rest.length = x.rest.length + 1 + y.rest.length ∧
    (x.concat s y).degree = x.degree + y.degree := by
  simp only [Run.concat,Run.degree,List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons]
  constructor <;> omega

theorem differentiateParent (s : Bool) (e : SupportedResolventWord) :
    ∀ x ∈ expand (differentiate s e), ∃ y ∈ expand e,
      x.rest.length = y.rest.length + 1 ∧ x.degree = y.degree := by
  induction e with
  | zero => simp [differentiate,expand]
  | single b => simp [differentiate,expand,Run.concat,Run.degree,long]
  | regular => simp [differentiate,expand,Run.concat,Run.degree,long]
  | add a b ha hb =>
    intro x hx
    rw [differentiate,expand] at hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨u,hu,h⟩ := ha x hx
      exact ⟨u,List.mem_append_left _ hu,h⟩
    · obtain ⟨u,hu,h⟩ := hb x hx
      exact ⟨u,List.mem_append_right _ hu,h⟩
  | join b a c ha hc =>
    intro x hx
    rw [differentiate,expand] at hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨u,hu,hmem⟩ := List.mem_flatMap.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmem
      obtain ⟨w,hw,he⟩ := ha _ hu
      refine ⟨w.concat b v,List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,?_⟩
      have := concatDegrees u v b
      have := concatDegrees w v b
      omega
    · obtain ⟨u,hu,hmem⟩ := List.mem_flatMap.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmem
      obtain ⟨w,hw,he⟩ := hc _ hv
      refine ⟨u.concat b w,List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,?_⟩
      have := concatDegrees u v b
      have := concatDegrees u w b
      omega

theorem Homogeneous.derivative {e : SupportedResolventWord} {m q : ℕ} (h : Homogeneous e m q)
    (s : Bool) : Homogeneous (differentiate s e) (m+1) q := by
  intro x hx
  obtain ⟨y,hy,hl,hd⟩ := differentiateParent s e x hx
  obtain ⟨h1,h2⟩ := h y hy
  exact ⟨by omega,hd.trans h2⟩

def derivatives (e : SupportedResolventWord) (l : List Bool) :=
  l.foldr differentiate e

theorem Homogeneous.iterate {e : SupportedResolventWord} {m q : ℕ} (h : Homogeneous e m q)
    (l : List Bool) : Homogeneous (derivatives e l) (m+l.length) q := by
  induction l with
  | nil => exact h
  | cons s l ih => rw [List.length_cons,← Nat.add_assoc]; exact ih.derivative s

def termCount (e : SupportedResolventWord) (n : ℕ) :=
  Finset.univ.sup fun σ : Fin n → Bool => (expand (derivatives e (List.ofFn σ))).length

theorem termCountBound (e : SupportedResolventWord) (l : List Bool) :
    (expand (derivatives e l)).length ≤ termCount e l.length := by
  have h := Finset.le_sup (f:=fun σ : Fin l.length → Bool =>
    (expand (derivatives e (List.ofFn σ))).length) (Finset.mem_univ l.get)
  simpa [termCount] using h

#print axioms Homogeneous.iterate
end PolynomialWigner.Paper45
