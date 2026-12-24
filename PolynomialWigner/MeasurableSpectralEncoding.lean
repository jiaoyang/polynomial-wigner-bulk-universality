import PolynomialWigner.MicroscopicSpectralRealization
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A Borel inverse for the characteristic-polynomial encoding of ordered real spectra.
This constructs measurable eigenvalue labels without assuming a measurable eigenbasis. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1000000

abbrev OrderedRealSpectrum (N : ℕ) := {x : Fin N → ℝ // Monotone x}

instance (N : ℕ) : BorelSpace (OrderedRealSpectrum N) :=
  Subtype.borelSpace {x : Fin N → ℝ | Monotone x}

theorem isClosed_monotone_spectrum (N : ℕ) : IsClosed {x : Fin N → ℝ | Monotone x} := by
  have he : {x : Fin N → ℝ | Monotone x} =
      ⋂ i, ⋂ j, ⋂ (_ : i≤j), {x : Fin N → ℝ | x i≤x j} := by
    ext x; simp [Monotone]
  rw [he]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
    (fun _ => isClosed_le (continuous_apply i) (continuous_apply j))))

instance (N : ℕ) : PolishSpace (OrderedRealSpectrum N) :=
  (isClosed_monotone_spectrum N).polishSpace

def realSpectrumPolynomial {N : ℕ} (x : Fin N → ℝ) : Polynomial ℂ :=
  ∏ i, (Polynomial.X-Polynomial.C (x i:ℂ))

theorem realSpectrumPolynomial_natDegree {N : ℕ} (x : Fin N → ℝ) :
    (realSpectrumPolynomial x).natDegree≤N := by
  unfold realSpectrumPolynomial
  calc
    _ ≤ ∑ i : Fin N, (Polynomial.X-Polynomial.C (x i:ℂ)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ = N := by simp

def spectrumEncoding (N : ℕ) (x : OrderedRealSpectrum N) : Fin (N+1) → ℂ :=
  fun j => ∏ i, ((j.val:ℂ)-(x.val i:ℂ))

theorem spectrumEncoding_continuous (N : ℕ) : Continuous (spectrumEncoding N) := by
  apply continuous_pi
  intro j
  unfold spectrumEncoding
  apply continuous_finset_prod
  intro i _
  exact continuous_const.sub (Complex.continuous_ofReal.comp
    ((continuous_apply i).comp continuous_subtype_val))

theorem realSpectrumPolynomial_eq_of_encoding {N : ℕ} (x y : OrderedRealSpectrum N)
    (h : spectrumEncoding N x=spectrumEncoding N y) :
    realSpectrumPolynomial x.val=realSpectrumPolynomial y.val := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (N+1) => (i.val:ℂ))
  · intro i j hij
    apply Fin.ext
    change (i.val:ℂ)=(j.val:ℂ) at hij
    exact_mod_cast hij
  · intro i
    have hi := congrFun h i
    simpa only [Polynomial.eval_sub, realSpectrumPolynomial, Polynomial.eval_prod,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, spectrumEncoding] using hi
  · have hn := Polynomial.natDegree_sub_le (realSpectrumPolynomial x.val)
      (realSpectrumPolynomial y.val)
    have hm := max_le (realSpectrumPolynomial_natDegree x.val)
      (realSpectrumPolynomial_natDegree y.val)
    simpa only [Fintype.card_fin] using lt_of_le_of_lt (hn.trans hm) (Nat.lt_succ_self N)

theorem realSpectrumPolynomial_multiset_unique {N : ℕ} (x y : Fin N → ℝ)
    (h : realSpectrumPolynomial x=realSpectrumPolynomial y) :
    (Finset.univ : Finset (Fin N)).val.map x=(Finset.univ : Finset (Fin N)).val.map y := by
  have hr := congrArg Polynomial.roots h
  have hx := Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset (Fin N)).val.map (fun i => (x i:ℂ)))
  have hy := Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset (Fin N)).val.map (fun i => (y i:ℂ)))
  simp only [Multiset.map_map, Function.comp_def, Finset.prod_map_val] at hx hy
  have he := hx.symm.trans (hr.trans hy)
  have hre := congrArg (Multiset.map Complex.re) he
  simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hre

theorem spectrumEncoding_injective (N : ℕ) : Function.Injective (spectrumEncoding N) := by
  intro x y h
  obtain ⟨e,he⟩ := equiv_of_multiset_map_univ_eq x.val y.val
    (realSpectrumPolynomial_multiset_unique _ _ (realSpectrumPolynomial_eq_of_encoding x y h))
  have hxy : y.val ∘ e=x.val := funext he
  apply Subtype.ext
  calc
    x.val = y.val ∘ e := hxy.symm
    _ = y.val ∘ Equiv.refl _ := Tuple.unique_monotone
      (by rw [hxy]; exact x.property) (by simpa using y.property)
    _ = y.val := rfl

theorem spectrumEncoding_measurableEmbedding (N : ℕ) :
    MeasurableEmbedding (spectrumEncoding N) :=
  (spectrumEncoding_continuous N).measurableEmbedding (spectrumEncoding_injective N)

theorem exists_measurable_spectrumDecoder (N : ℕ) :
    ∃ d : (Fin (N+1) → ℂ) → Fin N → ℝ, Measurable d ∧
      ∀ x : OrderedRealSpectrum N, d (spectrumEncoding N x)=x.val := by
  obtain ⟨d,hd,he⟩ := (spectrumEncoding_measurableEmbedding N).exists_measurable_extend
    (g := fun x : OrderedRealSpectrum N => x.val) measurable_subtype_coe
    (fun _ => ⟨fun _ => 0⟩)
  exact ⟨d,hd,fun x => congrFun he x⟩

def spectrumDecoder (N : ℕ) : (Fin (N+1) → ℂ) → Fin N → ℝ :=
  Classical.choose (exists_measurable_spectrumDecoder N)

theorem spectrumDecoder_measurable (N : ℕ) : Measurable (spectrumDecoder N) :=
  (Classical.choose_spec (exists_measurable_spectrumDecoder N)).1

theorem spectrumDecoder_encoding {N : ℕ} (x : OrderedRealSpectrum N) :
    spectrumDecoder N (spectrumEncoding N x)=x.val :=
  (Classical.choose_spec (exists_measurable_spectrumDecoder N)).2 x

end PolynomialWigner
