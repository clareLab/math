module

public import B0105.Multilinear.Convolution
public import B0105.Multilinear.ZeroPattern

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function Module
open scoped Classical BigOperators ComplexConjugate

noncomputable section

section Defs

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*}

def IsCharacterSum {κ : Type} [Fintype κ] (β : κ → (ι → V) → K) (g : (ι → V) → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ℂ) (μ : J → κ → K), ∑ j, ‖a j‖ ≤ 1 ∧
    ∀ x, g x = ∑ j, a j * addCharacter K (∑ i, μ j i * β i x)

theorem IsCharacterSum.norm_le_one {κ : Type} [Fintype κ] {β : κ → (ι → V) → K}
    {g : (ι → V) → ℂ} (hg : IsCharacterSum β g) (x : ι → V) : ‖g x‖ ≤ 1 := by
  obtain ⟨J, _, a, μ, ha, hx⟩ := hg
  rw [hx x]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) ha)
  refine sum_congr rfl fun j _ => ?_
  rw [norm_mul, norm_addCharacter, mul_one]

theorem IsCharacterSum.eq_of_eq {κ : Type} [Fintype κ] {β : κ → (ι → V) → K}
    {g : (ι → V) → ℂ} (hg : IsCharacterSum β g) {x x' : ι → V} (h : ∀ i, β i x = β i x') :
    g x = g x' := by
  obtain ⟨J, _, a, μ, -, hx⟩ := hg
  rw [hx x, hx x']
  simp only [h]

def zeroIndicator {r : ℕ} (α : Fin r → (ι → V) → K) (x : ι → V) : ℝ :=
  if ∀ i, α i x = 0 then 1 else 0

omit [Fintype K] in
theorem zeroIndicator_nonneg {r : ℕ} (α : Fin r → (ι → V) → K) (x : ι → V) :
    0 ≤ zeroIndicator α x := by
  unfold zeroIndicator
  split_ifs <;> norm_num

omit [Fintype K] in
theorem zeroIndicator_le_one {r : ℕ} (α : Fin r → (ι → V) → K) (x : ι → V) :
    zeroIndicator α x ≤ 1 := by
  unfold zeroIndicator
  split_ifs <;> norm_num

end Defs

theorem indicator_eq_expect_addCharacter_pi {K : Type*} [Field K] [Fintype K] {u : ℕ}
    (z : Fin u → K) :
    ((if z = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) =
      𝔼 ν : Fin u → K, addCharacter K (∑ w, ν w * z w) := by
  have h := indicator_eq_expect_addCharacter (Pi.basisFun K (Fin u)) z
  simp only [Pi.basisFun_repr] at h
  convert h

theorem addCharacter_mul_conj {K : Type*} [Field K] [Fintype K] (a b : K) :
    addCharacter K a * conj (addCharacter K b) = addCharacter K (a - b) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

section Markov

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Fintype V]

omit [AddCommGroup V] in
theorem sum_card_update_mem (c : ι) (E : Set (ι → V)) :
    ∑ x, #{t | update x c t ∈ E} = Fintype.card V * #{x | x ∈ E} := by
  let σ : (ι → V) × V ≃ (ι → V) × V :=
    { toFun := fun p => (update p.1 c p.2, p.1 c)
      invFun := fun p => (update p.1 c p.2, p.1 c)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  calc ∑ x, #{t | update x c t ∈ E} =
        ∑ p : (ι → V) × V, (if update p.1 c p.2 ∈ E then 1 else 0) := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ => card_filter _ _
    _ = ∑ p : (ι → V) × V, (if p.1 ∈ E then 1 else 0) :=
        Fintype.sum_equiv σ _ _ fun p => rfl
    _ = Fintype.card V * #{x | x ∈ E} := by
        rw [Fintype.sum_prod_type, card_filter, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ E <;> simp [hx]

theorem card_mul_le_of_dense_columns {c : ι} {E : Set (ι → V)} {Y : Set (ι → V)} {θ : ℝ}
    (hY : ∀ x ∈ Y, θ * Fintype.card V ≤ #{t | update x c t ∈ E}) :
    (#{x | x ∈ Y} : ℝ) * θ ≤ #{x | x ∈ E} := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : (#{x | x ∈ Y} : ℝ) * (θ * Fintype.card V) ≤
      ∑ x ∈ univ.filter (fun x => x ∈ Y), (#{t | update x c t ∈ E} : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => hY x (by simpa using hx)
  have h2 : ∑ x ∈ univ.filter (fun x => x ∈ Y), (#{t | update x c t ∈ E} : ℝ) ≤
      ∑ x, (#{t | update x c t ∈ E} : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have h3 : ∑ x, (#{t | update x c t ∈ E} : ℝ) = Fintype.card V * #{x | x ∈ E} := by
    rw [← Nat.cast_sum, sum_card_update_mem, Nat.cast_mul]
  have h4 : (Fintype.card V : ℝ) * ((#{x | x ∈ Y} : ℝ) * θ) ≤
      (Fintype.card V : ℝ) * #{x | x ∈ E} :=
    calc (Fintype.card V : ℝ) * ((#{x | x ∈ Y} : ℝ) * θ) =
          (#{x | x ∈ Y} : ℝ) * (θ * Fintype.card V) := by ring
      _ ≤ _ := h1.trans (h2.trans h3.le)
  exact le_of_mul_le_mul_left h4 hV

end Markov

end

end B0105
