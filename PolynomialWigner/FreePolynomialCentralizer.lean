import PolynomialWigner.FreeBertiniFamilies
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Low-degree rational-relation foundations for the general free Bertini
proof. All results here are proved in the literal free polynomial algebra.
The centralizer and universal skew-field existence theorems are not assumed. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

/-- Substituting a nonconstant free polynomial in a nonzero univariate
polynomial is nonzero and multiplies the degrees exactly. Over ℂ this follows
by factoring one scalar root at a time, using the already proved free degree
product formula; no commutativity of the free variables is used. -/
theorem aeval_freePolynomial_degree (p : NCPolynomial k) (hp : Nonconstant p)
    (q : Polynomial ℂ) (hq : q≠0) :
    Polynomial.aeval p q≠0 ∧ freeDegree (Polynomial.aeval p q)=q.natDegree*freeDegree p := by
  suffices h : ∀n : ℕ,∀q : Polynomial ℂ,q.natDegree=n → q≠0 →
      Polynomial.aeval p q≠0 ∧ freeDegree (Polynomial.aeval p q)=q.natDegree*freeDegree p from
    h q.natDegree q rfl hq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hdeg hq
    by_cases hn : n=0
    · have hd : q.natDegree=0 := hdeg.trans hn
      have he := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hc : q.coeff 0≠0 := by
        intro hc
        apply hq
        rw [he,hc,map_zero]
      rw [he,Polynomial.aeval_C]
      exact ⟨(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℂ (NCPolynomial k))).mpr hc,
        by simp⟩
    · have hd : q.degree≠0 := ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_root q hd
      obtain ⟨g,hg⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hg0 : g≠0 := by intro hz; apply hq; simpa [hz] using hg
      have hgd : g.natDegree<n := by
        have hh := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hg0
        rw [←hg,Polynomial.natDegree_X_sub_C,hdeg] at hh
        omega
      have hi := ih g.natDegree hgd g rfl hg0
      have hlevel := (nonconstant_sub_scalar_iff p a).mpr hp
      rw [hg,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
      refine ⟨mul_ne_zero hlevel.ne_zero hi.1,?_⟩
      rw [freeDegree_mul _ _ hlevel.ne_zero hi.1,freeDegree_sub_scalar,hi.2,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hg0,Polynomial.natDegree_X_sub_C]
      ring

/-- Every nonconstant free polynomial is transcendental over its scalar
field, expressed as injectivity of its univariate evaluation map. -/
theorem aeval_freePolynomial_injective (p : NCPolynomial k) (hp : Nonconstant p) :
    Function.Injective (Polynomial.aeval p : Polynomial ℂ →ₐ[ℂ] NCPolynomial k) := by
  intro q r hqr
  by_contra hne
  have hz : Polynomial.aeval p (q-r)=0 := by rw [map_sub,hqr,sub_self]
  exact (aeval_freePolynomial_degree p hp (q-r) (sub_ne_zero.mpr hne)).1 hz

/-- Bézout in the univariate scalar polynomial ring clears the denominator
of a rational relation. This avoids a common-right-factor/Cohn argument at
this step of the low-degree intertwiner proof. -/
theorem aeval_coprime_relation_left_factor (p b₁ b₂ : NCPolynomial k)
    (q₁ q₂ : Polynomial ℂ) (hcop : IsCoprime q₁ q₂)
    (hrel : Polynomial.aeval p q₁*b₂=Polynomial.aeval p q₂*b₁) :
    ∃b : NCPolynomial k,b₁=Polynomial.aeval p q₁*b := by
  obtain ⟨u,v,huv⟩ := hcop
  refine ⟨Polynomial.aeval p u*b₁+Polynomial.aeval p v*b₂,?_⟩
  have hbez : Polynomial.aeval p u*Polynomial.aeval p q₁+
      Polynomial.aeval p v*Polynomial.aeval p q₂=1 := by
    simpa only [map_add,map_mul,map_one] using congrArg (Polynomial.aeval p) huv
  have hc (a b : Polynomial ℂ) : Polynomial.aeval p a*Polynomial.aeval p b=
      Polynomial.aeval p b*Polynomial.aeval p a := by rw [←map_mul,←map_mul,mul_comm a b]
  calc
    b₁=(Polynomial.aeval p u*Polynomial.aeval p q₁+Polynomial.aeval p v*Polynomial.aeval p q₂)*b₁ := by rw [hbez,one_mul]
    _ = Polynomial.aeval p q₁*(Polynomial.aeval p u*b₁)+
        Polynomial.aeval p q₁*(Polynomial.aeval p v*b₂) := by
      rw [add_mul,mul_assoc,mul_assoc,←hrel,←mul_assoc,←mul_assoc,hc u q₁,hc v q₁]
      simp only [mul_assoc]
    _ = _ := (mul_add _ _ _).symm

/-- A nonzero state polynomial shorter than `p` cannot have a nonconstant
univariate denominator in `p`. -/
theorem low_degree_coprime_relation_denominator_constant
    (p b₁ b₂ : NCPolynomial k) (hp : Nonconstant p) (hb₁ : b₁≠0)
    (hdeg : freeDegree b₁<freeDegree p) (q₁ q₂ : Polynomial ℂ)
    (hq₁ : q₁≠0) (hcop : IsCoprime q₁ q₂)
    (hrel : Polynomial.aeval p q₁*b₂=Polynomial.aeval p q₂*b₁) :
    q₁.natDegree=0 := by
  obtain ⟨b,hb⟩ := aeval_coprime_relation_left_factor p b₁ b₂ q₁ q₂ hcop hrel
  have hb0 : b≠0 := by intro hz; apply hb₁; simpa [hz] using hb
  have ha := aeval_freePolynomial_degree p hp q₁ hq₁
  have hd := freeDegree_mul (Polynomial.aeval p q₁) b ha.1 hb0
  rw [←hb,ha.2] at hd
  have hpp := (nonconstant_iff_freeDegree_pos p).mp hp
  by_contra hn
  have hge : freeDegree p≤q₁.natDegree*freeDegree p := by
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
  omega

/-- Coprime rational relations between two nonzero polynomials shorter than
`p` force scalar proportionality. This is the final uniqueness step of the
free-Bertini intertwiner argument, proved without a centralizer assumption. -/
theorem low_degree_rational_relation_proportional
    (p b₁ b₂ : NCPolynomial k) (hp : Nonconstant p) (hb₁ : b₁≠0) (hb₂ : b₂≠0)
    (hd₁ : freeDegree b₁<freeDegree p) (hd₂ : freeDegree b₂<freeDegree p)
    (q₁ q₂ : Polynomial ℂ) (hq₁ : q₁≠0) (hq₂ : q₂≠0) (hcop : IsCoprime q₁ q₂)
    (hrel : Polynomial.aeval p q₁*b₂=Polynomial.aeval p q₂*b₁) :
    ∃z : ℂ,z≠0 ∧ b₂=z • b₁ := by
  have hdq₁ := low_degree_coprime_relation_denominator_constant p b₁ b₂ hp hb₁ hd₁ q₁ q₂ hq₁ hcop hrel
  have hdq₂ := low_degree_coprime_relation_denominator_constant p b₂ b₁ hp hb₂ hd₂ q₂ q₁ hq₂ hcop.symm hrel.symm
  have he₁ := Polynomial.eq_C_of_natDegree_eq_zero hdq₁
  have he₂ := Polynomial.eq_C_of_natDegree_eq_zero hdq₂
  have ha : q₁.coeff 0≠0 := by intro hz; apply hq₁; rw [he₁,hz,map_zero]
  have hb : q₂.coeff 0≠0 := by intro hz; apply hq₂; rw [he₂,hz,map_zero]
  have hr : q₁.coeff 0 • b₂=q₂.coeff 0 • b₁ := by
    rw [he₁,he₂,Polynomial.aeval_C,Polynomial.aeval_C] at hrel
    simpa only [Algebra.smul_def] using hrel
  refine ⟨q₂.coeff 0/q₁.coeff 0,div_ne_zero hb ha,?_⟩
  calc
    b₂=(q₁.coeff 0)⁻¹ • (q₁.coeff 0 • b₂) := by rw [smul_smul,inv_mul_cancel₀ ha,one_smul]
    _ = (q₁.coeff 0)⁻¹ • (q₂.coeff 0 • b₁) := by rw [hr]
    _ = _ := by rw [smul_smul,div_eq_mul_inv,mul_comm]

end PolynomialWigner
