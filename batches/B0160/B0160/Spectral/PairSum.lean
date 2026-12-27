module

public import B0160.Spectral.Projection
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace B0160

open Matrix
open scoped Kronecker

variable {K : Type*} [CommRing K] {α β γ δ : Type*}

theorem sum_kronecker {ι : Type*} (s : Finset ι) (A : ι → Matrix α β K) (B : Matrix γ δ K) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext i j
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem kronecker_sub (A : Matrix α β K) (B C : Matrix γ δ K) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [mul_sub]

variable {N : ℕ} [NeZero N] {w ζ : K} {D : Type*} [Fintype D] [DecidableEq D]

def eigenKroneckerSum (w ζ : K) (F : ZMod N → Matrix α β K) (X : Matrix D D K) :
    Matrix (D × α) (D × β) K :=
  ∑ j, eigenprojection w ζ X j ⊗ₖ F j

def pairSum (w ζ : K) (X Y : Matrix D D K) (H : ZMod N → ZMod N → Matrix α β K) :
    Matrix (D × α) (D × β) K :=
  ∑ p : ZMod N × ZMod N, (eigenprojection w ζ X p.1 * eigenprojection w ζ Y p.2) ⊗ₖ H p.1 p.2

theorem pairSum_add (X Y : Matrix D D K) (H H' : ZMod N → ZMod N → Matrix α β K) :
    pairSum w ζ X Y (fun i j => H i j + H' i j) = pairSum w ζ X Y H + pairSum w ζ X Y H' := by
  simp only [pairSum, Matrix.kronecker_add, Finset.sum_add_distrib]

theorem pairSum_sub (X Y : Matrix D D K) (H H' : ZMod N → ZMod N → Matrix α β K) :
    pairSum w ζ X Y (fun i j => H i j - H' i j) = pairSum w ζ X Y H - pairSum w ζ X Y H' := by
  simp only [pairSum, kronecker_sub, Finset.sum_sub_distrib]

theorem pairSum_congr (X Y : Matrix D D K) {H H' : ZMod N → ZMod N → Matrix α β K}
    (h : ∀ i j, H i j = H' i j) : pairSum w ζ X Y H = pairSum w ζ X Y H' := by
  simp only [pairSum, h]

variable (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1)
include hζ hw

theorem eigenKroneckerSum_eq_pairSum_left (X Y : Matrix D D K) (G : ZMod N → Matrix α β K) :
    eigenKroneckerSum w ζ G X = pairSum w ζ X Y fun i _ => G i := by
  unfold eigenKroneckerSum pairSum
  rw [Fintype.sum_prod_type]
  dsimp only
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_kronecker, ← Finset.mul_sum, sum_eigenprojection hζ hw, mul_one]

theorem eigenKroneckerSum_eq_pairSum_right (X Y : Matrix D D K) (G : ZMod N → Matrix α β K) :
    eigenKroneckerSum w ζ G Y = pairSum w ζ X Y fun _ j => G j := by
  unfold eigenKroneckerSum pairSum
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_kronecker, ← Finset.sum_mul, sum_eigenprojection hζ hw, one_mul]

theorem pairSum_const (X Y : Matrix D D K) (M : Matrix α β K) :
    pairSum (N := N) w ζ X Y (fun _ _ => M) = 1 ⊗ₖ M := by
  unfold pairSum
  rw [← sum_kronecker, Fintype.sum_prod_type, ← Finset.sum_mul_sum, sum_eigenprojection hζ hw,
    sum_eigenprojection hζ hw, mul_one]

theorem pairSum_add_eq {X Y : Matrix D D K} (hXY : Commute X Y) (hX : X ^ N = 1)
    (hY : Y ^ N = 1) (G : ZMod N → Matrix α β K) :
    pairSum w ζ X Y (fun i j => G (i + j)) = eigenKroneckerSum w ζ G (X * Y) := by
  unfold eigenKroneckerSum pairSum
  simp_rw [eigenprojection_mul_eq hζ hw hXY hX hY, sum_kronecker]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (p.1 + p.2)]
  · rw [ite_eq_left rfl]
  · intro s _ hs
    rw [ite_eq_right fun h => hs h.symm, zero_kronecker]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [NeZero N] hw in
theorem smul_one_pow (c : ZMod N) : (ζ ^ c.val • (1 : Matrix D D K)) ^ N = 1 := by
  rw [smul_pow, one_pow, ← pow_mul, mul_comm, pow_mul, hζ.1, one_pow, one_smul]

theorem eigenKroneckerSum_smul_one_mul {Y : Matrix D D K} (hY : Y ^ N = 1) (c : ZMod N)
    (G : ZMod N → Matrix α β K) :
    eigenKroneckerSum w ζ G ((ζ ^ c.val • (1 : Matrix D D K)) * Y) =
      eigenKroneckerSum w ζ (fun s => G (s + c)) Y := by
  rw [← pairSum_add_eq hζ hw ((Commute.one_left Y).smul_left _) (smul_one_pow hζ c) hY]
  unfold pairSum eigenKroneckerSum
  simp_rw [eigenprojection_smul_one hζ hw]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left rfl, one_mul, add_comm]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right hi, zero_mul, zero_kronecker]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem eigenprojection_pair_mul {X Y : Matrix D D K} (hXY : Commute X Y) (hX : X ^ N = 1)
    (hY : Y ^ N = 1) (p q : ZMod N × ZMod N) :
    eigenprojection w ζ X p.1 * eigenprojection w ζ Y p.2 *
        (eigenprojection w ζ X q.1 * eigenprojection w ζ Y q.2) =
      if p = q then eigenprojection w ζ X p.1 * eigenprojection w ζ Y p.2 else 0 := by
  rw [(commute_eigenprojection hXY.symm p.2 q.1).mul_mul_mul_comm, eigenprojection_mul hζ hw hX,
    eigenprojection_mul hζ hw hY]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]

end B0160
