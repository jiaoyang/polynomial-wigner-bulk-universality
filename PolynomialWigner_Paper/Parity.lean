import PolynomialWigner.TraceCuts

/-! Appendix A.4. Every direction has a source bit and the opposite target
bit. A link records the actual chain and the two indices used in its block. -/
namespace PolynomialWigner.Paper45
variable {α : Type*}

structure Cycle (α : Type*) where
  start : Bool
  rest : List (α × Bool)
  last : α

abbrev Link (α : Type*) := α × Bool × Bool

def linksFrom (start prev : Bool) (last : α) : List (α × Bool) → List (Link α)
  | [] => [(last,!prev,start)]
  | (b,x)::xs => (b,!prev,x) :: linksFrom start x last xs

def Cycle.links (c : Cycle α) := linksFrom c.start c.start c.last c.rest
def Cycle.insertions (c : Cycle α) := c.rest.length + 1

def site {ι : Type*} (i j : ι) (s : Bool) := if s then j else i

def offCount : List (Link α) → ℕ
  | [] => 0
  | (_,a,b)::l => (if a=b then 0 else 1) + offCount l

theorem linksParity (a b : Bool) (z : α) (l : List (α × Bool)) :
    offCount (linksFrom a b z l) % 2 =
      (l.length + 1 + (if a=b then 0 else 1)) % 2 := by
  induction l generalizing b with
  | nil => cases a <;> cases b <;> simp [linksFrom,offCount]
  | cons c l ih =>
    rcases c with ⟨x,y⟩
    have h := ih y
    cases a <;> cases b <;> cases y <;>
      simp only [linksFrom,offCount,List.length_cons,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at * <;> omega

theorem Cycle.parity (c : Cycle α) : offCount c.links % 2 = c.insertions % 2 := by
  simpa [Cycle.links,Cycle.insertions] using linksParity c.start c.start c.last c.rest

theorem offCount_append (s t : List (Link α)) : offCount (s++t) = offCount s + offCount t := by
  induction s with
  | nil => simp [offCount]
  | cons a l ih => rcases a with ⟨a,b,c⟩; simp [offCount,ih,add_assoc]

theorem allParity (l : List (Cycle α)) :
    offCount (l.flatMap Cycle.links) % 2 = (l.map Cycle.insertions).sum % 2 := by
  induction l with
  | nil => simp [offCount]
  | cons c l ih =>
    have h := c.parity
    simp only [List.flatMap_cons,offCount_append,List.map_cons,List.sum_cons]
    omega

theorem selectedLink (l : List (Link α)) (h : offCount l ≠ 0) :
    ∃ t ∈ l, t.2.1 ≠ t.2.2 := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons t l ih =>
    rcases t with ⟨c,x,y⟩
    by_cases he : x=y
    · have hn : offCount l ≠ 0 := by simpa [offCount,he] using h
      obtain ⟨a,ha,hb⟩ := ih hn
      exact ⟨a,List.mem_cons_of_mem _ ha,hb⟩
    · exact ⟨_,List.mem_cons_self,he⟩

/-- The first cycle is P. The remaining list can contain any number of Y
or conjugate Y cycles. The derivative order is the number of insertions
minus the initial direction of P. The witness retains the chain itself. -/
theorem productParity {ι : Type*} (i j : ι) (hij : i ≠ j)
    (p : Cycle α) (ys : List (Cycle α)) :
    let n := p.rest.length + (ys.map Cycle.insertions).sum
    let cuts := (p::ys).flatMap Cycle.links
    offCount cuts % 2 = (n+1) % 2 ∧
      (n = 2 → ∃ t ∈ cuts, site i j t.2.1 ≠ site i j t.2.2) := by
  intro n cuts
  have he : offCount cuts % 2 = (n+1) % 2 := by
    unfold cuts n
    rw [allParity,List.map_cons,List.sum_cons,Cycle.insertions]
    omega
  refine ⟨he,fun hn => ?_⟩
  obtain ⟨⟨c,x,y⟩,ht,hd⟩ := selectedLink cuts (by omega)
  refine ⟨(c,x,y),ht,?_⟩
  cases x <;> cases y <;> simp_all [site,Ne.symm hij]

#print axioms productParity
end PolynomialWigner.Paper45
