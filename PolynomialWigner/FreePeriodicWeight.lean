import PolynomialWigner.FreeCentralizerFiniteGeneration
import Mathlib.Data.Nat.Digits

/-! A numerical version of the periodic-word order used to construct a
nonconstant polynomial-valued homomorphism on finitely generated free
subalgebras. Concatenation averages the two periodic weights strictly; words
of a fixed length and weight are identical. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

def freeWordCode (w : List (Fin k)) : ℕ := Nat.ofDigits (k+1) (w.map Fin.val)

def freePeriodicWeight (w : List (Fin k)) : ℝ :=
  (freeWordCode w:ℝ)/((k+1:ℝ)^w.length-1)

lemma freeWordCode_append (u v : List (Fin k)) :
    freeWordCode (u++v)=freeWordCode u+(k+1)^u.length*freeWordCode v := by
  simp only [freeWordCode,List.map_append,Nat.ofDigits_append,List.length_map]

lemma freePeriodicDenominator_pos (hk : 0<k) (w : List (Fin k)) (hw : w≠[]) :
    0<(k+1:ℝ)^w.length-1 := by
  have hk' : 1<(k+1:ℝ) := by exact_mod_cast Nat.lt_succ_of_le hk
  exact sub_pos.mpr (one_lt_pow₀ hk' (by simpa using hw))

lemma freePeriodicWeight_eq_of_code (u v : List (Fin k))
    (hlen : u.length=v.length) (hcode : freeWordCode u=freeWordCode v) :
    freePeriodicWeight u=freePeriodicWeight v := by simp only [freePeriodicWeight,hlen,hcode]

lemma freeWordCode_injective_of_length (hk : 0<k) (u v : List (Fin k))
    (hlen : u.length=v.length) (hcode : freeWordCode u=freeWordCode v) : u=v := by
  have hmap : u.map Fin.val=v.map Fin.val := by
    apply Nat.ofDigits_inj_of_len_eq (by omega : 1<k+1)
      (by simpa using hlen) ?_ ?_ hcode
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      omega
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      omega
  exact List.map_injective_iff.mpr Fin.val_injective hmap

lemma freePeriodicWeight_injective_of_length (hk : 0<k) (u v : List (Fin k))
    (hlen : u.length=v.length) (he : freePeriodicWeight u=freePeriodicWeight v) : u=v := by
  by_cases hu : u=[]
  · subst u
    have hv : v=[] := List.length_eq_zero_iff.mp hlen.symm
    exact hv.symm
  have hd := freePeriodicDenominator_pos hk u hu
  apply freeWordCode_injective_of_length hk u v hlen
  apply Nat.cast_injective (R:=ℝ)
  exact (div_left_inj' hd.ne').mp (by simpa only [freePeriodicWeight,←hlen] using he)

/-- The extremal-word filter is multiplicative: among two words with weights
at most t, the concatenation attains t exactly when both factors do. -/
theorem freePeriodicWeight_append_le_eq (hk : 0<k) (u v : List (Fin k))
    (hu : u≠[]) (hv : v≠[]) (t : ℝ)
    (hu_le : freePeriodicWeight u≤t) (hv_le : freePeriodicWeight v≤t) :
    freePeriodicWeight (u++v)≤t ∧
      (freePeriodicWeight (u++v)=t ↔ freePeriodicWeight u=t ∧ freePeriodicWeight v=t) := by
  have hdu := freePeriodicDenominator_pos hk u hu
  have hdv := freePeriodicDenominator_pos hk v hv
  have hduv := freePeriodicDenominator_pos hk (u++v) (by simp [hu])
  have hbu : 0<(k+1:ℝ)^u.length := pow_pos (by positivity) _
  have hu' := (div_le_iff₀ hdu).mp hu_le
  have hv' := (div_le_iff₀ hdv).mp hv_le
  have hecode : (freeWordCode (u++v):ℝ)=
      (freeWordCode u:ℝ)+(k+1:ℝ)^u.length*(freeWordCode v:ℝ) := by
    rw [freeWordCode_append]
    push_cast
    rfl
  have heden : (k+1:ℝ)^(u++v).length-1=
      ((k+1:ℝ)^u.length-1)+(k+1:ℝ)^u.length*((k+1:ℝ)^v.length-1) := by
    rw [List.length_append,pow_add]
    ring
  constructor
  · apply (div_le_iff₀ hduv).mpr
    rw [hecode,heden]
    nlinarith [mul_le_mul_of_nonneg_left hv' hbu.le]
  · rw [freePeriodicWeight,div_eq_iff hduv.ne',hecode,heden]
    constructor
    · intro he
      have hv_mul := mul_le_mul_of_nonneg_left hv' hbu.le
      have hu_eq : (freeWordCode u:ℝ)=t*((k+1:ℝ)^u.length-1) := by nlinarith
      have hv_eq : (freeWordCode v:ℝ)=t*((k+1:ℝ)^v.length-1) := by nlinarith
      exact ⟨(div_eq_iff hdu.ne').mpr hu_eq,(div_eq_iff hdv.ne').mpr hv_eq⟩
    · rintro ⟨he_u,he_v⟩
      have he_u' := (div_eq_iff hdu.ne').mp he_u
      have he_v' := (div_eq_iff hdv.ne').mp he_v
      rw [he_u',he_v']
      ring

end PolynomialWigner
