module

public import B0057.Gowers.Cube

@[expose] public section

namespace B0182

open Finset B0057
open scoped BigOperators ComplexConjugate

theorem norm_expect_le {ι : Type*} {s : Finset ι} {f : ι → ℂ} :
    ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem expect_vertex_eq_complex {α : Type*} [AddCommGroup α] [Fintype α] {s : ℕ}
    (g : α → ℂ) : 𝔼 c : Fin (s + 1) → α, g (c 0) = 𝔼 x, g x := by
  rw [expect_fin_cons]
  simp only [Fin.cons_zero]
  exact Finset.expect_congr rfl fun x _ => Fintype.expect_const _

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem gowersAvg_one (f : G → ℂ) : gowersAvg 1 f = ((‖𝔼 x, f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersAvg_succ_eq]
  simp only [cubeProduct_fin_zero _ (fun i => i.elim0), Fintype.expect_const]

theorem norm_gowersInner_le_one {s : ℕ} (F : (Fin s → Bool) → G → ℂ)
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1) : ‖gowersInner s F‖ ≤ 1 :=
  norm_expect_le_one _ fun x => norm_expect_le_one _ fun h => norm_cubeProduct_le_one F hF x h

theorem norm_gowersAvg_le_one {s : ℕ} (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖gowersAvg s f‖ ≤ 1 :=
  norm_gowersInner_le_one _ fun _ => hf

omit [Fintype G] in
theorem norm_mulDeriv_le_one (a : G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) :
    ‖mulDeriv a f x‖ ≤ 1 := by
  rw [mulDeriv, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

end B0182
