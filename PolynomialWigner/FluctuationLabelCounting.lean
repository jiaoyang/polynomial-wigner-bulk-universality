import PolynomialWigner.IndependentWordMoments

/-! Counting the singleton labels in fluctuation-averaging moments. A word
with `l` singleton labels and length `n` uses at most `(n+l)/2` distinct
labels. The dimension exponent therefore compensates exactly for the extra
small factor supplied by each singleton resolvent expansion. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι : Type*} [DecidableEq ι]

def singletonLabels {n : ℕ} (f : Fin n → ι) : Finset ι :=
  (wordSupport f).filter (fun i=>wordMultiplicity f i=1)

theorem singletonLabels_card_le {n : ℕ} (f : Fin n → ι) :
    (singletonLabels f).card≤n := by
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
  simpa only [wordSupport,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_image_le (s:=(Finset.univ:Finset (Fin n))) (f:=f))

theorem twice_support_card_le_length_add_singletons {n : ℕ} (f : Fin n → ι) :
    2*(wordSupport f).card≤n+(singletonLabels f).card := by
  have hsum : (∑i∈wordSupport f,((if wordMultiplicity f i=1 then (1:ℕ) else 0)+
      wordMultiplicity f i)) = (singletonLabels f).card+n := by
    rw [Finset.sum_add_distrib,sum_wordMultiplicity]
    simp [singletonLabels,Finset.sum_boole]
  have h := Finset.sum_le_sum (s:=wordSupport f) (f:=fun _=>(2:ℕ))
    (g:=fun i=>(if wordMultiplicity f i=1 then (1:ℕ) else 0)+wordMultiplicity f i) (by
      intro i hi
      have hm := wordMultiplicity_pos_of_mem f i hi
      dsimp only
      split_ifs <;> omega)
  rw [hsum] at h
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.mul_comm,Nat.add_comm] using h

theorem exists_singleton_word_factorization [Nonempty ι] {n r : ℕ}
    (f : Fin n → ι) (hf : (wordSupport f).card≤r) :
    ∃ (a : Fin r → ι) (b : Fin n → Fin r),∀j,a (b j)=f j := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(wordSupport f)≤Fintype.card (Fin r) by simpa using hf)
  let a : Fin r → ι := Function.extend e (fun x:↥(wordSupport f)=>x.val)
    (fun _=>Classical.choice inferInstance)
  let b : Fin n → Fin r := fun j=>e ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  exact ⟨a,b,fun _=>e.injective.extend_apply _ _ _⟩

theorem card_singleton_words_support_le [Fintype ι] [Nonempty ι] (n r : ℕ) :
    (Finset.univ.filter (fun f:Fin n→ι=>(wordSupport f).card≤r)).card≤
      (Fintype.card ι)^r*r^n := by
  classical
  let encode : (Fin r→ι)×(Fin n→Fin r)→(Fin n→ι) := fun p j=>p.1 (p.2 j)
  have hsub : Finset.univ.filter (fun f:Fin n→ι=>(wordSupport f).card≤r)⊆
      Finset.univ.image encode := by
    intro f hf
    obtain ⟨a,b,h⟩ := exists_singleton_word_factorization f (Finset.mem_filter.mp hf).2
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,funext h⟩
  apply (Finset.card_le_card hsub).trans
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    (Finset.card_image_le (s:=Finset.univ) (f:=encode))

/-- The combinatorial count used in every even moment of the averaged
centered inverse-diagonal source. The constant has no ambient-size factor. -/
theorem card_words_with_singletons_le [Fintype ι] [Nonempty ι] (n l : ℕ) :
    (Finset.univ.filter (fun f:Fin n→ι=>(singletonLabels f).card=l)).card≤
      (Fintype.card ι)^((n+l)/2)*((n+l)/2)^n := by
  apply (Finset.card_le_card ?_).trans (card_singleton_words_support_le n ((n+l)/2))
  intro f hf
  have hs := twice_support_card_le_length_add_singletons f
  rw [(Finset.mem_filter.mp hf).2] at hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

/-- Exact compensation between the number of labels and the singleton
gain, with the natural lower bound `N ψ² ≥ 1`. -/
theorem singleton_scale_compensation (N ψ : ℝ) (hN : 0≤N) (hψ : 0≤ψ)
    (hψ₁ : ψ≤1) (hlower : 1≤N*ψ^2) (n l : ℕ) (hl : l≤n) :
    N^((n+l)/2)*ψ^(n+l)≤N^n*ψ^(2*n) := by
  have hr : (n+l)/2≤n := by omega
  have htwo : 2*((n+l)/2)≤n+l := Nat.mul_div_le _ _
  calc
    _ ≤ N^((n+l)/2)*ψ^(2*((n+l)/2)) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hψ hψ₁ htwo)
        (pow_nonneg hN _)
    _ = (N*ψ^2)^((n+l)/2) := by rw [mul_pow,←pow_mul]
    _ ≤ (N*ψ^2)^n := pow_le_pow_right₀ hlower hr
    _ = _ := by rw [mul_pow,←pow_mul]

/-- Summing all joint moments after singleton cancellation costs only a
constant depending on the moment order. This is the finite-dimensional
counting step of fluctuation averaging. -/
theorem sum_singleton_gain_le [Fintype ι] [Nonempty ι] (n : ℕ)
    (ψ : ℝ) (hψ : 0≤ψ) (hψ₁ : ψ≤1)
    (hlower : 1≤(Fintype.card ι:ℝ)*ψ^2)
    (F : (Fin n→ι)→ℝ) (C : ℝ) (hC : 0≤C)
    (hF : ∀f,F f≤C*ψ^(n+(singletonLabels f).card)) :
    (∑f,F f)≤(n+1:ℝ)*(n:ℝ)^n*C*(Fintype.card ι:ℝ)^n*ψ^(2*n) := by
  have hpartition : (∑f,F f)=∑l∈Finset.range (n+1),
      ∑f∈Finset.univ.filter (fun f:Fin n→ι=>(singletonLabels f).card=l),F f := by
    exact (Finset.sum_fiberwise_of_maps_to
      (s:=Finset.univ) (t:=Finset.range (n+1))
      (g:=fun f:Fin n→ι=>(singletonLabels f).card)
      (fun f _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (singletonLabels_card_le f))) F).symm
  rw [hpartition]
  calc
    _ ≤ ∑l∈Finset.range (n+1), (n:ℝ)^n*C*(Fintype.card ι:ℝ)^n*ψ^(2*n) := by
      apply Finset.sum_le_sum
      intro l hl
      have hl' : l≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      let s := Finset.univ.filter (fun f:Fin n→ι=>(singletonLabels f).card=l)
      have hc : (s.card:ℝ)≤(Fintype.card ι:ℝ)^((n+l)/2)*((n+l)/2:ℕ)^n := by
        exact_mod_cast card_words_with_singletons_le (ι:=ι) n l
      have hr : ((n+l)/2:ℕ)≤n := by omega
      calc
        _ ≤ ∑f∈s,C*ψ^(n+l) := Finset.sum_le_sum (fun f hf=>by
          simpa only [(Finset.mem_filter.mp hf).2] using hF f)
        _ = (s.card:ℝ)*(C*ψ^(n+l)) := by simp
        _ ≤ ((Fintype.card ι:ℝ)^((n+l)/2)*((n+l)/2:ℕ)^n)*(C*ψ^(n+l)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ((((n+l)/2:ℕ):ℝ)^n*C)*
            ((Fintype.card ι:ℝ)^((n+l)/2)*ψ^(n+l)) := by ring
        _ ≤ ((n:ℝ)^n*C)*((Fintype.card ι:ℝ)^n*ψ^(2*n)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast hr) n) hC
          · exact singleton_scale_compensation _ ψ (by positivity) hψ hψ₁ hlower n l hl'
          · positivity
          · positivity
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring

end PolynomialWigner
