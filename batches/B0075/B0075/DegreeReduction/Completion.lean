module

public import B0075.Gowers.Cube
public import B0075.Polynomial.Morphism

@[expose] public section

namespace B0075

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {V : Type*} [AddCommGroup V] {X : Type*} (S : Nilspace X)

theorem parallelepiped_mem_cube {φ : V → X}
    (hφ : (CubeStructure.degree 1 V).IsMorphism S.toCubeStructure φ) {n : ℕ} (x : V)
    (h : Fin n → V) : (fun ω => φ (x + cubeSum ω h)) ∈ S.cube n :=
  hφ n _ (parallelepiped_mem x h)

open scoped Classical in
def completions [Fintype X] (n : ℕ) (x₀ : X) : Finset ((Fin n → Fin 2) → X) :=
  univ.filter fun c => c 1 = x₀ ∧ c ∈ S.cube n

theorem card_completions_le [Fintype X] (n : ℕ) (x₀ : X) :
    (completions S n x₀).card ≤ Fintype.card X ^ (2 ^ n) := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem indicator_eq_sum_completions [Fintype X] [DecidableEq X] {k : ℕ} (hk : S.IsStep k)
    {φ : V → X} (hφ : (CubeStructure.degree 1 V).IsMorphism S.toCubeStructure φ) (x₀ : X)
    (x : V) (h : Fin (k + 1) → V) :
    (if φ (x + cubeSum (1 : Fin (k + 1) → Fin 2) h) = x₀ then (1 : ℂ) else 0) =
      ∑ c ∈ completions S (k + 1) x₀, ∏ ω ∈ univ.erase (1 : Fin (k + 1) → Fin 2),
        (if φ (x + cubeSum ω h) = c ω then (1 : ℂ) else 0) := by
  classical
  let c₀ : (Fin (k + 1) → Fin 2) → X := fun ω =>
    if ω = (1 : Fin (k + 1) → Fin 2) then x₀ else φ (x + cubeSum ω h)
  simp only [prod_boole]
  have hiffc : ∀ c ∈ completions S (k + 1) x₀,
      ((∀ ω ∈ univ.erase (1 : Fin (k + 1) → Fin 2), φ (x + cubeSum ω h) = c ω) ↔ c = c₀) := by
    intro c hc
    have htop : c (1 : Fin (k + 1) → Fin 2) = x₀ := by
      simp only [completions, mem_filter, mem_univ, true_and] at hc
      exact hc.1
    constructor
    · intro hoff
      funext ω
      by_cases hω : ω = (1 : Fin (k + 1) → Fin 2)
      · rw [hω, htop]
        simp [c₀]
      · simp [c₀, hω, hoff ω (mem_erase.2 ⟨hω, mem_univ _⟩)]
    · rintro rfl ω hω
      simp [c₀, (mem_erase.1 hω).1]
  symm
  refine (sum_congr rfl (g := fun c => if c = c₀ then (1 : ℂ) else 0)
    fun c hc => ?_).trans ?_
  · simp only [hiffc c hc]
  rw [sum_ite_eq']
  have hmem : c₀ ∈ completions S (k + 1) x₀ ↔ c₀ ∈ S.cube (k + 1) := by
    simp [completions, c₀]
  simp only [hmem]
  have hiff : c₀ ∈ S.cube (k + 1) ↔ φ (x + cubeSum (1 : Fin (k + 1) → Fin 2) h) = x₀ := by
    constructor
    · intro hc
      have h2 := hk _ hc _ (parallelepiped_mem_cube S hφ x h) fun ω hω => by
        simp [c₀, hω]
      have h3 := congrFun h2 (1 : Fin (k + 1) → Fin 2)
      simp [c₀] at h3
      exact h3.symm
    · intro htop
      have : c₀ = fun ω => φ (x + cubeSum ω h) := by
        funext ω
        by_cases hω : ω = (1 : Fin (k + 1) → Fin 2)
        · rw [hω]
          simp [c₀, htop]
        · simp [c₀, hω]
      rw [this]
      exact parallelepiped_mem_cube S hφ x h
  by_cases htop : φ (x + cubeSum (1 : Fin (k + 1) → Fin 2) h) = x₀
  · simp [hiff.2 htop, htop]
  · have hnc : ¬ c₀ ∈ S.cube (k + 1) := fun h' => htop (hiff.1 h')
    simp [hnc, htop]

theorem sum_eq_card_mul_expect_cube [Fintype V] {s : ℕ} (g : V → ℂ) :
    ∑ z, g z = Fintype.card V * 𝔼 x, 𝔼 h : Fin s → V, g (x + cubeSum (1 : Fin s → Fin 2) h) := by
  have h1 : 𝔼 x, 𝔼 h : Fin s → V, g (x + cubeSum (1 : Fin s → Fin 2) h) = 𝔼 z, g z := by
    rw [Finset.expect_comm]
    have : ∀ h : Fin s → V, 𝔼 x, g (x + cubeSum (1 : Fin s → Fin 2) h) = 𝔼 z, g z :=
      fun h => expect_add_right g _
    simp only [this]
    exact Finset.expect_const univ_nonempty _
  rw [h1, Finset.expect_eq_sum_div_card, card_univ, mul_div_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

end

end B0075
