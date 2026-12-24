import PolynomialWigner_Paper.FirstEnergy
import PolynomialWigner_Paper.CovSource

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1000000

def powers (m n : ℕ) (y : ℂ) := y^m * star y^n
def powerStep (m n : ℕ) (y v : ℂ) :=
  ((m:ℂ)*y^(m-1)*v)*star y^n + y^m*((n:ℂ)*star y^(n-1)*star v)

theorem powersNorm (m n : ℕ) (y : ℂ) : ‖powers m n y‖ = ‖y‖^(m+n) := by
  simp [powers,norm_mul,pow_add]

theorem stepNorm (m n : ℕ) (y v : ℂ) :
    ‖powerStep m n y v‖ ≤ ((m+n:ℕ):ℝ)*‖y‖^(m+n-1)*‖v‖ := by
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_pow,norm_star,Complex.norm_natCast,Nat.cast_add]
  rw [add_mul,add_mul]
  apply add_le_add
  · cases m with
    | zero => simp
    | succ m =>
      rw [show m+1+n-1=m+n by omega,pow_add,Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  · cases n with
    | zero => simp
    | succ n =>
      rw [show m+(n+1)-1=m+n by omega,pow_add,Nat.add_sub_cancel]
      exact le_of_eq (by ring)

theorem powerD {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) (m n : ℕ) :
    HasDerivAt (fun t => powers m n (f t)) (powerStep m n (f 0) v) 0 := by
  have hd {g : ℝ → ℂ} {u : ℂ} (hg : HasDerivAt g u 0) (p : ℕ) :
      HasDerivAt (fun t => g t ^ p) ((p:ℂ)*g 0^(p-1)*u) 0 :=
    (hasDerivAt_pow p (g 0)).comp 0 hg
  exact (hd h m).mul (hd h.star n)

def entryD (A B : InternalMatrix d) (D : Blocks d N) (L : PairMatrix d N) :=
  let R := invs L
  let Y := pairBlock R A
  project B (D * (singleBlock R false * D * Y + Y * D * singleBlock R true))

def stepTerm (m n : ℕ) (L : PairMatrix d N) (v : Coord k N) :=
  entryTest A B (physicalEntryDirection P.K v.1 v.2) L *
    powerStep m n (fluctuation P z A B L)
      (along (P.actualHermitianDirections v.1) (fluctuation P z A B) [v.2] L)

theorem productFirst (m n : ℕ) (L : PairMatrix d N) (hL : Valid L) (v : Coord k N) :
    let D := physicalEntryDirection P.K v.1 v.2
    along (P.actualHermitianDirections v.1) (productTest P z A B D m n) [v.2] L =
      entryD A B D L * powers m n (fluctuation P z A B L) + stepTerm P z A B m n L v := by
  intro D
  let U := P.actualHermitianDirections v.1
  have hh : along U (entryTest A B D) [v.2] L = entryD A B D L := by
    rw [entryDerivative _ _ _ _ _ _ hL]
    simp only [value,U,P.physicalBlocks_actualHermitianDirections]
    rfl
  have hd := (alongD (realP A B D) U [] L hL v.2).mul
    (powerD (alongD (realY P z A B) U [] L hL v.2) m n)
  rw [show shifted L (U v.2) 0=L by funext i; simp [shifted],hh] at hd
  have he : productTest P z A B D m n = fun T => entryTest A B D T *
      powers m n (fluctuation P z A B T) := by funext T; simp [productTest,powers,mul_assoc]
  rw [he]
  exact hd.deriv

#print axioms productFirst
end PolynomialWigner.Paper45
