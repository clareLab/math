module

public import B0076.Kraus.LocalOperation

@[expose] public section

namespace B0076

open Matrix Statements Finset
open scoped Kronecker ComplexOrder
open B0059

theorem polarization {M E : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup E] [Module ℂ E]
    (Φ : M → M → E) (h₁ : ∀ x x' y, Φ (x + x') y = Φ x y + Φ x' y)
    (h₂ : ∀ x y y', Φ x (y + y') = Φ x y + Φ x y')
    (h₃ : ∀ (c : ℂ) x y, Φ (c • x) y = c • Φ x y)
    (h₄ : ∀ (c : ℂ) x y, Φ x (c • y) = star c • Φ x y) (x y : M) :
    Φ x y = ∑ k ∈ range 4,
      (Complex.I ^ k / 4) • Φ (x + Complex.I ^ k • y) (x + Complex.I ^ k • y) := by
  have hexp : ∀ c : ℂ, Φ (x + c • y) (x + c • y) =
      Φ x x + star c • Φ x y + c • Φ y x + (c * star c) • Φ y y := by
    intro c
    simp only [h₁, h₂, h₃, h₄, smul_smul]
    abel
  simp only [hexp, smul_add, smul_smul, sum_add_distrib, ← sum_smul]
  have s₀ : ∑ k ∈ range 4, Complex.I ^ k / 4 = 0 := by
    simp [sum_range_succ, pow_succ, Complex.ext_iff]
    norm_num
  have s₁ : ∑ k ∈ range 4, Complex.I ^ k / 4 * star (Complex.I ^ k) = 1 := by
    simp [sum_range_succ, pow_succ, Complex.ext_iff]
    norm_num
  have s₂ : ∑ k ∈ range 4, Complex.I ^ k / 4 * Complex.I ^ k = 0 := by
    simp [sum_range_succ, pow_succ, Complex.ext_iff]
  have s₃ : ∑ k ∈ range 4, Complex.I ^ k / 4 * (Complex.I ^ k * star (Complex.I ^ k)) = 0 := by
    simp [sum_range_succ, pow_succ, Complex.ext_iff]
    norm_num
  rw [s₀, s₁, s₂, s₃]
  simp

theorem single_eq_sum_ad {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [DecidableEq A'] [DecidableEq B'] (p q : A' × B') (p' q' : A × B)
    (X : Matrix (A × B) (A × B) ℂ) :
    single p q (X p' q') = ∑ k ∈ range 4, (Complex.I ^ k / 4) • ∑ k' ∈ range 4,
      (Complex.I ^ k' / 4) • Ad ((single p.1 p'.1 1 + Complex.I ^ k • single q.1 q'.1 1) ⊗ₖ
        (single p.2 p'.2 1 + Complex.I ^ k' • single q.2 q'.2 1)) X := by
  have e : single p q (X p' q') = (single p.1 p'.1 (1 : ℂ) ⊗ₖ single p.2 p'.2 (1 : ℂ)) * X *
      (single q.1 q'.1 (1 : ℂ) ⊗ₖ single q.2 q'.2 (1 : ℂ))ᴴ := by
    rw [single_kronecker_single, single_kronecker_single, conjTranspose_single,
      single_mul_mul_single]
    simp
  rw [e]
  refine (polarization (fun M M' : Matrix A' A ℂ =>
      (M ⊗ₖ single p.2 p'.2 (1 : ℂ)) * X * (M' ⊗ₖ single q.2 q'.2 (1 : ℂ))ᴴ)
    (fun x x' y => by simp only [add_kronecker, Matrix.add_mul])
    (fun x y y' => by simp only [add_kronecker, conjTranspose_add, Matrix.mul_add])
    (fun c x y => by simp only [smul_kronecker, Matrix.smul_mul])
    (fun c x y => by simp only [smul_kronecker, conjTranspose_smul, Matrix.mul_smul])
    _ _).trans (sum_congr rfl fun k _ => ?_)
  congr 1
  exact polarization (fun N N' : Matrix B' B ℂ =>
      ((single p.1 p'.1 1 + Complex.I ^ k • single q.1 q'.1 1) ⊗ₖ N) * X *
        ((single p.1 p'.1 1 + Complex.I ^ k • single q.1 q'.1 1) ⊗ₖ N')ᴴ)
    (fun x x' y => by simp only [kronecker_add, Matrix.add_mul])
    (fun x y y' => by simp only [kronecker_add, conjTranspose_add, Matrix.mul_add])
    (fun c x y => by simp only [kronecker_smul, Matrix.smul_mul])
    (fun c x y => by simp only [kronecker_smul, conjTranspose_smul, Matrix.mul_smul]) _ _

theorem trace_gram_single_add_le {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (a a' : W) (b b' : V) {u : ℂ} (hu : ‖u‖ = 1) :
    (trace ((single a b (1 : ℂ) + u • single a' b' 1)ᴴ *
      (single a b (1 : ℂ) + u • single a' b' 1))).re ≤ 4 := by
  have hs : ∀ (a : W) (b : V), ∑ x, ∑ y, ‖(single a b (1 : ℂ)) x y‖ ^ 2 = 1 := by
    intro a b
    simp [single_apply, ite_and, apply_ite, sum_ite_eq]
  have hpt : ∀ x y, ‖(single a b (1 : ℂ) + u • single a' b' 1 : Matrix W V ℂ) x y‖ ^ 2 ≤
      2 * ‖single a b (1 : ℂ) x y‖ ^ 2 + 2 * ‖single a' b' (1 : ℂ) x y‖ ^ 2 := by
    intro x y
    have h := norm_add_le (single a b (1 : ℂ) x y) (u * single a' b' (1 : ℂ) x y)
    rw [norm_mul, hu, one_mul] at h
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h3 := sq_nonneg (‖single a b (1 : ℂ) x y‖ - ‖single a' b' (1 : ℂ) x y‖)
    nlinarith
  rw [trace_gram_re]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum, hs]
  norm_num

theorem eq_sum_re_smul {ι κ υ : Type} {N : Map ι κ} {G : υ → Map ι κ} {z : υ → ℂ}
    {s : Finset υ} (hN : ∀ X, N Xᴴ = (N X)ᴴ) (hG : ∀ u ∈ s, ∀ X, G u Xᴴ = (G u X)ᴴ)
    (h : ∀ X, N X = ∑ u ∈ s, z u • G u X) (X : Matrix ι ι ℂ) :
    N X = ∑ u ∈ s, ((z u).re : ℂ) • G u X := by
  have h₂ : N X = ∑ u ∈ s, star (z u) • G u X := by
    rw [← conjTranspose_conjTranspose (N X), ← hN, h, conjTranspose_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [conjTranspose_smul, hG u hu, conjTranspose_conjTranspose]
  have e : ∀ u, ((z u).re : ℂ) • G u X =
      (1 / 2 : ℂ) • (z u • G u X + star (z u) • G u X) := by
    intro u
    rw [← add_smul, smul_smul, Complex.re_eq_add_conj]
    congr 1
    show (z u + star (z u)) / 2 = 1 / 2 * (z u + star (z u))
    ring
  rw [sum_congr rfl fun u _ => e u, ← smul_sum, sum_add_distrib, ← h X, ← h₂,
    ← two_smul ℂ (N X), smul_smul]
  norm_num

theorem map_finset_sum {ι κ υ : Type} {N : Map ι κ} (hadd : ∀ X Y, N (X + Y) = N X + N Y)
    (h0 : N 0 = 0) (s : Finset υ) (f : υ → Matrix ι ι ℂ) :
    N (∑ u ∈ s, f u) = ∑ u ∈ s, N (f u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, hadd, ih]

variable {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Nonempty A'] [Nonempty B']

theorem hasDecomposition_of_sum_ad {υ : Type} (s : Finset υ) (z : υ → ℂ)
    (C : υ → Matrix A' A ℂ) (D : υ → Matrix B' B ℂ) {N : Map (A × B) (A' × B')}
    (hherm : ∀ X, N Xᴴ = (N X)ᴴ) (hN : ∀ X, N X = ∑ u ∈ s, z u • Ad (C u ⊗ₖ D u) X) :
    HasDecomposition IsSignedLO N
      (∑ u ∈ s, ‖z u‖ * ((trace ((C u)ᴴ * C u)).re * (trace ((D u)ᴴ * D u)).re)) := by
  have h := HasDecomposition.sum s fun u _ =>
    (hasDecomposition_ad 1 (by simp) (C u) (D u)).smul (z u).re
  refine (h.congr fun X => ?_).mono (sum_le_sum fun u _ => ?_)
  · rw [eq_sum_re_smul (G := fun u X => Ad (C u ⊗ₖ D u) X) hherm
      (fun u _ X => ad_conjTranspose _ X) hN X]
    simp
  · exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
      (mul_nonneg (trace_gram_re_nonneg _) (trace_gram_re_nonneg _))

omit [Nonempty A'] [Nonempty B'] in
theorem eq_sum_single_of_linear {N : Map (A × B) (A' × B')}
    (hadd : ∀ X Y, N (X + Y) = N X + N Y) (hsmul : ∀ (z : ℂ) X, N (z • X) = z • N X)
    (X : Matrix (A × B) (A × B) ℂ) :
    N X = ∑ p', ∑ q', ∑ p, ∑ q, N (single p' q' 1) p q • single p q (X p' q') := by
  have h0 : N 0 = 0 := by simpa using hsmul 0 0
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [map_finset_sum hadd h0]
  refine sum_congr rfl fun p' _ => ?_
  rw [map_finset_sum hadd h0]
  refine sum_congr rfl fun q' _ => ?_
  rw [show single p' q' (X p' q') = X p' q' • single p' q' (1 : ℂ) by
      rw [smul_single, smul_eq_mul, mul_one], hsmul]
  conv_lhs => rw [matrix_eq_sum_single (N (single p' q' 1))]
  rw [smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [smul_single, smul_single, smul_eq_mul, smul_eq_mul, mul_comm]

theorem hasDecomposition_of_linear {N : Map (A × B) (A' × B')}
    (hadd : ∀ X Y, N (X + Y) = N X + N Y) (hsmul : ∀ (z : ℂ) X, N (z • X) = z • N X)
    (hherm : ∀ X, N Xᴴ = (N X)ᴴ) :
    HasDecomposition IsSignedLO N
      (16 * ∑ p', ∑ q', ∑ p, ∑ q, ‖N (single p' q' 1) p q‖) := by
  have hrep : ∀ X, N X = ∑ i ∈ (univ ×ˢ univ ×ˢ univ ×ˢ univ) ×ˢ (range 4 ×ˢ range 4),
      (N (single i.1.1 i.1.2.1 1) i.1.2.2.1 i.1.2.2.2 * (Complex.I ^ i.2.1 / 4) *
        (Complex.I ^ i.2.2 / 4)) •
      Ad ((single i.1.2.2.1.1 i.1.1.1 1 + Complex.I ^ i.2.1 • single i.1.2.2.2.1 i.1.2.1.1 1) ⊗ₖ
        (single i.1.2.2.1.2 i.1.1.2 1 + Complex.I ^ i.2.2 • single i.1.2.2.2.2 i.1.2.1.2 1)) X := by
    intro X
    rw [eq_sum_single_of_linear hadd hsmul X]
    simp only [sum_product, single_eq_sum_ad, smul_sum, smul_smul, mul_assoc]
  refine (hasDecomposition_of_sum_ad _ _ _ _ hherm hrep).mono ?_
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  have hI : ∀ k : ℕ, ‖Complex.I ^ k‖ = 1 := fun k => by rw [norm_pow, Complex.norm_I, one_pow]
  refine le_of_le_of_eq (sum_le_sum
    (g := fun i => ‖N (single i.1.1 i.1.2.1 1) i.1.2.2.1 i.1.2.2.2‖) fun i _ => ?_) ?_
  · rw [norm_mul, norm_mul, norm_div, norm_div, hI, hI, h4]
    have hC := trace_gram_single_add_le i.1.2.2.1.1 i.1.2.2.2.1 i.1.1.1 i.1.2.1.1 (hI i.2.1)
    have hD := trace_gram_single_add_le i.1.2.2.1.2 i.1.2.2.2.2 i.1.1.2 i.1.2.1.2 (hI i.2.2)
    calc _ ≤ ‖N (single i.1.1 i.1.2.1 1) i.1.2.2.1 i.1.2.2.2‖ * (1 / 4) * (1 / 4) * (4 * 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hC hD (trace_gram_re_nonneg _) (by norm_num))
            (by positivity)
      _ = _ := by ring
  · rw [sum_product]
    simp only [sum_const, card_product, card_range, nsmul_eq_mul, sum_product, ← mul_sum]
    norm_num

end B0076
