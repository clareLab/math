module

public import B0182.Correspondence.Sampling
public import B0182.HostKra.Cube

@[expose] public section

namespace B0182

open Finset
open scoped BigOperators ComplexConjugate

section Pattern

variable {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}

def translatePattern {t : ℕ} (f : G → ℂ) (h : Fin t → G) (x : G) : (Fin t → ZMod m) → ℂ :=
  fun a => f (x + ∑ j, (a j).val • h j)

noncomputable def patternCubeProduct {s t : ℕ} (f : G → ℂ) (F : ((Fin t → ZMod m) → ℂ) → ℂ)
    (h : Fin t → G) (x : G) (y : Fin s → G) : ℂ :=
  ∏ ω : Fin s → Bool, (starRingEnd ℂ)^[#{i | ω i}]
    (F (translatePattern f h (x + ∑ i, if ω i then y i else 0)))

omit [Fintype G] in
theorem norm_patternCubeProduct_le_one {s t : ℕ} {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1)
    (h : Fin t → G) (x : G) (y : Fin s → G) : ‖patternCubeProduct f F h x y‖ ≤ 1 :=
  B0057.norm_prod_le_one _ _ fun ω _ => by
    rw [iterate_conj_norm]
    exact hF _ fun a => hf _

noncomputable def sampledCubeAverage [NeZero m] (s : ℕ) {t n : ℕ} (f : G → ℂ)
    (F : ((Fin t → ZMod m) → ℂ) → ℂ) (h : Fin t → G) (h' : Fin n → G) : ℂ :=
  𝔼 x : G, 𝔼 c : Fin s → Fin t → ZMod m, 𝔼 c' : Fin s → Fin n → ZMod m,
    patternCubeProduct f F h x (combinationHom c h + combinationHom c' h')

noncomputable def patternCubeAverage (s : ℕ) {t : ℕ} (f : G → ℂ)
    (F : ((Fin t → ZMod m) → ℂ) → ℂ) (h : Fin t → G) : ℂ :=
  𝔼 x : G, 𝔼 y : Fin s → G, patternCubeProduct f F h x y

theorem expect_norm_sq_sampledCubeAverage_sub_le [NeZero m] (hG : ∀ g : G, m • g = 0)
    (s : ℕ) {t n : ℕ} {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) (h : Fin t → G) :
    𝔼 h' : Fin n → G, ‖sampledCubeAverage s f F h h' - patternCubeAverage s f F h‖ ^ 2 ≤
      4 * ∑ p ∈ m.primeFactors, ((s + s : ℕ) : ℝ) * p ^ (s + s) / p ^ n := by
  have key := expect_norm_sq_sampling_le (X := G × (Fin s → Fin t → ZMod m)) (n := n) hG
    (fun i y => patternCubeProduct f F h i.1 (combinationHom i.2 h + y))
    (fun i => 𝔼 y : Fin s → G, patternCubeProduct f F h i.1 y) (C := 1)
    (fun i y => norm_patternCubeProduct_le_one hf hF h _ _)
    (fun i => Fintype.expect_equiv (Equiv.addLeft (combinationHom i.2 h)) _ _ fun _ => rfl)
  rw [one_pow, mul_one] at key
  refine (le_of_eq ?_).trans key
  refine expect_congr rfl fun h' _ => ?_
  congr 2
  simp only [expect_sub_distrib, Fintype.expect_const, B0057.expect_prod_type,
    sampledCubeAverage, patternCubeAverage]

theorem expect_ite_lt_norm_le {ι : Type*} [Fintype ι] (Z : ι → ℂ) {a : ℝ} (ha : 0 < a) :
    𝔼 i, (if a < ‖Z i‖ then (1 : ℝ) else 0) ≤ (𝔼 i, ‖Z i‖ ^ 2) / a ^ 2 := by
  rw [Finset.expect_div]
  refine expect_le_expect fun i _ => ?_
  split_ifs with hi
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ ha.le hi.le 2
  · positivity

end Pattern

end B0182
