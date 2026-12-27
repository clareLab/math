module

public import B0118.Statements.Main

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}

def precompose (g : Equiv.Perm V) : (V → Fin p) ≃ (V → Fin p) where
  toFun c := c ∘ g
  invFun c := c ∘ g.symm
  left_inv c := by funext x; simp
  right_inv c := by funext x; simp

theorem sum_comp_perm {M : Type} [AddCommMonoid M] (g : Equiv.Perm V) (F : (V → Fin p) → M) :
    ∑ c, F (c ∘ g) = ∑ c, F c :=
  Fintype.sum_equiv (precompose g) _ _ (fun _ => rfl)

def correlation (ψ : (V → Fin p) → ℂ) (g : Equiv.Perm V) : ℂ :=
  ∑ c, star (ψ c) * ψ (c ∘ g)

theorem sum_star_comp_mul_comp (ψ : (V → Fin p) → ℂ) (g h : Equiv.Perm V) :
    ∑ c, star (ψ (c ∘ g)) * ψ (c ∘ h) = correlation ψ (g⁻¹ * h) := by
  have key := sum_comp_perm g (fun c => star (ψ c) * ψ (c ∘ ⇑(g⁻¹ * h)))
  beta_reduce at key
  rw [correlation, ← key]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  funext x
  simp

theorem correlation_inv (ψ : (V → Fin p) → ℂ) (g : Equiv.Perm V) :
    correlation ψ g⁻¹ = star (correlation ψ g) := by
  have h := sum_star_comp_mul_comp ψ g 1
  rw [mul_one] at h
  rw [← h, correlation, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_comm]

theorem re_correlation_inv (ψ : (V → Fin p) → ℂ) (g : Equiv.Perm V) :
    (correlation ψ g⁻¹).re = (correlation ψ g).re := by
  rw [correlation_inv]
  simp

theorem swapEnergy_eq (ψ : (V → Fin p) → ℂ) (i j : V) :
    swapEnergy p ψ i j = (correlation ψ 1).re - (correlation ψ (Equiv.swap i j)).re := by
  unfold swapEnergy correlation
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Equiv.Perm.coe_one, Function.comp_id, mul_sub]

theorem swapEnergy_self (ψ : (V → Fin p) → ℂ) (i : V) : swapEnergy p ψ i i = 0 := by
  simp [swapEnergy]

theorem swapEnergy_comm (ψ : (V → Fin p) → ℂ) (i j : V) :
    swapEnergy p ψ i j = swapEnergy p ψ j i := by
  simp [swapEnergy, Equiv.swap_comm]

theorem re_star_mul_self_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem star_sum_mul_sum {ι : Type} [Fintype ι] (u : ι → ℝ) (z w : ι → ℂ) :
    star (∑ i, (u i : ℂ) * z i) * ∑ j, (u j : ℂ) * w j =
      ∑ i, ∑ j, ((u i * u j : ℝ) : ℂ) * (star (z i) * w j) := by
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem gram_expansion {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℝ) (z : ι → κ → ℂ) :
    (∑ x, star (∑ i, (u i : ℂ) * z i x) * ∑ j, (u j : ℂ) * z j x).re =
      ∑ i, ∑ j, u i * u j * (∑ x, star (z i x) * z j x).re := by
  simp_rw [star_sum_mul_sum]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem gram_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℝ) (z : ι → κ → ℂ) :
    0 ≤ ∑ i, ∑ j, u i * u j * (∑ x, star (z i x) * z j x).re := by
  rw [← gram_expansion, Complex.re_sum]
  exact Finset.sum_nonneg fun x _ => re_star_mul_self_nonneg _

end

end B0118
