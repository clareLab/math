module

public import B0059.Basic.Matrix

@[expose] public section

namespace B0059

open Matrix

noncomputable section

structure ColumnMonomial (ι κ : Type) where
  tgt : ι → κ
  amp : ι → ℂ

def ColumnMonomial.mat {ι κ : Type} [DecidableEq κ] (M : ColumnMonomial ι κ) : Matrix κ ι ℂ :=
  fun y x => if M.tgt x = y then M.amp x else 0

def ColumnMonomial.comp {ι κ μ : Type} (N : ColumnMonomial κ μ) (M : ColumnMonomial ι κ) :
    ColumnMonomial ι μ :=
  ⟨N.tgt ∘ M.tgt, fun x => N.amp (M.tgt x) * M.amp x⟩

theorem ColumnMonomial.mat_apply {ι κ : Type} [DecidableEq κ] (M : ColumnMonomial ι κ) (y : κ)
    (x : ι) : M.mat y x = if M.tgt x = y then M.amp x else 0 := rfl

theorem ColumnMonomial.comp_tgt {ι κ μ : Type} (N : ColumnMonomial κ μ) (M : ColumnMonomial ι κ)
    (x : ι) : (N.comp M).tgt x = N.tgt (M.tgt x) := rfl

theorem ColumnMonomial.comp_amp {ι κ μ : Type} (N : ColumnMonomial κ μ) (M : ColumnMonomial ι κ)
    (x : ι) : (N.comp M).amp x = N.amp (M.tgt x) * M.amp x := rfl

theorem ColumnMonomial.mat_comp {ι κ μ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq μ]
    (N : ColumnMonomial κ μ) (M : ColumnMonomial ι κ) : N.mat * M.mat = (N.comp M).mat := by
  ext z x
  rw [Matrix.mul_apply, Finset.sum_eq_single (M.tgt x)]
  · by_cases h : N.tgt (M.tgt x) = z <;> simp [ColumnMonomial.mat, ColumnMonomial.comp, h]
  · intro b _ hb
    simp [ColumnMonomial.mat, Ne.symm hb]
  · simp

theorem ColumnMonomial.gram_apply {ι κ : Type} [Fintype κ] [DecidableEq κ] (M : ColumnMonomial ι κ)
    (x x' : ι) :
    (M.matᴴ * M.mat) x x' = if M.tgt x = M.tgt x' then star (M.amp x) * M.amp x' else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (M.tgt x)]
  · by_cases h : M.tgt x = M.tgt x'
    · simp [ColumnMonomial.mat, h]
    · simp [ColumnMonomial.mat, h, Ne.symm h]
  · intro b _ hb
    simp [ColumnMonomial.mat, Ne.symm hb]
  · simp

theorem ColumnMonomial.complete_of_tgt {ι κ O : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype O] (M : O → ColumnMonomial ι κ) (τ : ι → κ) (hτ : ∀ o, (M o).tgt = τ)
    (h : ∀ x x', τ x = τ x' →
      ∑ o, star ((M o).amp x) * (M o).amp x' = if x = x' then 1 else 0) :
    ∑ o, (M o).matᴴ * (M o).mat = 1 := by
  ext x x'
  rw [Matrix.sum_apply]
  simp only [ColumnMonomial.gram_apply, hτ]
  by_cases hx : τ x = τ x'
  · simp only [ite_eq_left hx]
    rw [h x x' hx, Matrix.one_apply]
  · simp only [ite_eq_right hx, Finset.sum_const_zero]
    rw [Matrix.one_apply, ite_eq_right]
    rintro rfl
    exact hx rfl

theorem ColumnMonomial.unitary_of {ι : Type} [Fintype ι] [DecidableEq ι] (M : ColumnMonomial ι ι)
    (hb : Function.Injective M.tgt) (ha : ∀ x, ‖M.amp x‖ = 1) : M.matᴴ * M.mat = 1 := by
  ext x x'
  rw [ColumnMonomial.gram_apply, Matrix.one_apply]
  by_cases h : x = x'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, star_mul_self_eq, ha, one_pow, Complex.ofReal_one]
  · rw [ite_eq_right (fun e => h (hb e)), ite_eq_right h]

theorem complete_sandwich {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O]
    (N : O → Matrix ι ι ℂ) (V V' : Matrix ι ι ℂ) (hN : ∑ o, (N o)ᴴ * N o = 1)
    (hV : Vᴴ * V = 1) (hV' : V'ᴴ * V' = 1) :
    ∑ o, (V' * N o * V)ᴴ * (V' * N o * V) = 1 := by
  have e : ∀ o, (V' * N o * V)ᴴ * (V' * N o * V) = Vᴴ * ((N o)ᴴ * N o) * V := by
    intro o
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V'ᴴ V', hV', Matrix.one_mul]
  simp only [e]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hN, Matrix.mul_one, hV]

theorem complete_prod {ι O O' : Type} [Fintype ι] [DecidableEq ι] [Fintype O] [Fintype O']
    (N : O → Matrix ι ι ℂ) (N' : O' → Matrix ι ι ℂ) (hN : ∑ o, (N o)ᴴ * N o = 1)
    (hN' : ∑ o, (N' o)ᴴ * N' o = 1) :
    ∑ p : O × O', (N' p.2 * N p.1)ᴴ * (N' p.2 * N p.1) = 1 := by
  rw [Fintype.sum_prod_type]
  dsimp only
  have e : ∀ o, ∑ c, (N' c * N o)ᴴ * (N' c * N o) = (N o)ᴴ * N o := by
    intro o
    have h : ∀ c, (N' c * N o)ᴴ * (N' c * N o) = (N o)ᴴ * ((N' c)ᴴ * N' c) * N o := by
      intro c
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [h]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hN', Matrix.mul_one]
  simp only [e]
  exact hN

theorem complete_mul_right {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O]
    (N : O → Matrix ι ι ℂ) (V : Matrix ι ι ℂ) (hN : ∑ o, (N o)ᴴ * N o = 1)
    (hV : Vᴴ * V = 1) : ∑ o, (N o * V)ᴴ * (N o * V) = 1 := by
  have h := complete_sandwich N V 1 hN hV (by simp)
  simpa only [Matrix.one_mul] using h

theorem complete_mul_left {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O]
    (N : O → Matrix ι ι ℂ) (V : Matrix ι ι ℂ) (hN : ∑ o, (N o)ᴴ * N o = 1)
    (hV : Vᴴ * V = 1) : ∑ o, (V * N o)ᴴ * (V * N o) = 1 := by
  have h := complete_sandwich N 1 V hN (by simp) hV
  simpa only [Matrix.mul_one] using h

end

end B0059
