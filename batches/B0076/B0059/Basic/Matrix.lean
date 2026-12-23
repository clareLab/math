module

public import B0059.Statements.Main

@[expose] public section

namespace B0059

open Matrix Statements

noncomputable section
open scoped Kronecker

def Ad {ι κ : Type} [Fintype ι] (K : Matrix κ ι ℂ) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  K * X * Kᴴ

def matrixUnit {ι : Type} [DecidableEq ι] (p q : ι) : Matrix ι ι ℂ :=
  fun x y => if x = p ∧ y = q then 1 else 0

def sqNorm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

theorem ad_ad {ι κ μ : Type} [Fintype ι] [Fintype κ] (M : Matrix μ κ ℂ) (N : Matrix κ ι ℂ)
    (X : Matrix ι ι ℂ) : Ad M (Ad N X) = Ad (M * N) X := by
  simp only [Ad, conjTranspose_mul, Matrix.mul_assoc]

theorem ad_smul {ι κ : Type} [Fintype ι] (K : Matrix κ ι ℂ) (z : ℂ) (X : Matrix ι ι ℂ) :
    Ad K (z • X) = z • Ad K X := by
  simp only [Ad, Matrix.mul_smul, Matrix.smul_mul]

theorem ad_sum {ι κ Q : Type} [Fintype ι] (K : Matrix κ ι ℂ) (s : Finset Q)
    (X : Q → Matrix ι ι ℂ) : Ad K (∑ q ∈ s, X q) = ∑ q ∈ s, Ad K (X q) := by
  simp only [Ad, Matrix.mul_sum, Matrix.sum_mul]

theorem ad_kron_ad {α β : Type} [Fintype α] [Fintype β] (P P' : Matrix α α ℂ)
    (Q Q' : Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    Ad (P ⊗ₖ Q) (Ad (P' ⊗ₖ Q') X) = Ad ((P * P') ⊗ₖ (Q * Q')) X := by
  rw [ad_ad, ← mul_kronecker_mul]

theorem hasSum_apply {Q m n : Type} {f : Q → Matrix m n ℂ} {a : Matrix m n ℂ} (h : HasSum f a)
    (i : m) (j : n) : HasSum (fun t => f t i j) (a i j) :=
  Pi.hasSum.mp (Pi.hasSum.mp h i) j

theorem sum_kronecker {Q l m n p : Type} (s : Finset Q) (A : Q → Matrix l m ℂ)
    (B : Matrix n p ℂ) : (∑ q ∈ s, A q) ⊗ₖ B = ∑ q ∈ s, A q ⊗ₖ B := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kronecker_sum {Q l m n p : Type} (s : Finset Q) (A : Matrix l m ℂ)
    (B : Q → Matrix n p ℂ) : A ⊗ₖ (∑ q ∈ s, B q) = ∑ q ∈ s, A ⊗ₖ B q := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

theorem ad_matrixUnit_apply {ι κ : Type} [Fintype ι] [DecidableEq ι] (M : Matrix κ ι ℂ) (p q : ι)
    (x y : κ) : Ad M (matrixUnit p q) x y = M x p * star (M y q) := by
  simp only [Ad, Matrix.mul_apply, matrixUnit, conjTranspose_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

theorem mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq]

theorem star_dotProduct_self {ι : Type} [Fintype ι] (u : ι → ℂ) :
    star u ⬝ᵥ u = (sqNorm u : ℂ) := by
  show ∑ i, star (u i) * u i = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => star_mul_self_eq (u i)

theorem dotProduct_gram {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix κ ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = (sqNorm (B *ᵥ x) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    star_dotProduct_self]

theorem sqNorm_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqNorm_single {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι) :
    sqNorm (Pi.single w (1 : ℂ) : ι → ℂ) = 1 := by
  rw [sqNorm, Finset.sum_eq_single w]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem gram_diag_re {ι κ : Type} [Fintype κ] (B : Matrix κ ι ℂ) (x : ι) :
    ((Bᴴ * B) x x).re = ∑ z, ‖B z x‖ ^ 2 := by
  have h : (Bᴴ * B) x x = ((∑ z, ‖B z x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun z _ => star_mul_self_eq (B z x)
  rw [h, Complex.ofReal_re]

theorem norm_sum_mul_sq_le {ι : Type} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le s fun i => a i * b i).trans_eq
      (Finset.sum_congr rfl fun i _ => norm_mul (a i) (b i))
  calc ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)

end

end B0059
