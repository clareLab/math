module

public import B0167.Hypergraph.Octopus
public import B0167.Hypergraph.Shuffle
public import B0118.Comparison.InterchangeComparison
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0167

open Finset Matrix B0118

noncomputable section

variable {n : ℕ}

def transpositionLaplacian (G : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j, (G σ - G (σ * Equiv.swap i j))

theorem dotProduct_transpositionLaplacian (F G : Equiv.Perm (Fin n) → ℝ) :
    F ⬝ᵥ transpositionLaplacian G =
      ∑ i, ∑ j, ∑ σ, F σ * (G σ - G (σ * Equiv.swap i j)) := by
  simp only [dotProduct, transpositionLaplacian, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem blockEnergy_univ (G : Equiv.Perm (Fin n) → ℝ) :
    blockEnergy G univ = G ⬝ᵥ transpositionLaplacian G := by
  rw [dotProduct_transpositionLaplacian]
  rfl

theorem dotProduct_transpositionLaplacian_comm (F G : Equiv.Perm (Fin n) → ℝ) :
    F ⬝ᵥ transpositionLaplacian G = G ⬝ᵥ transpositionLaplacian F := by
  rw [dotProduct_transpositionLaplacian, dotProduct_transpositionLaplacian]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_mul_comp_mul_swap F G i j]
  congr 1
  · exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

theorem transpositionLaplacian_smul (c : ℝ) (G : Equiv.Perm (Fin n) → ℝ) :
    transpositionLaplacian (fun σ => c * G σ) = fun σ => c * transpositionLaplacian G σ := by
  funext σ
  simp only [transpositionLaplacian, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem transpositionLaplacian_sub (F G : Equiv.Perm (Fin n) → ℝ) :
    transpositionLaplacian (fun σ => F σ - G σ) =
      fun σ => transpositionLaplacian F σ - transpositionLaplacian G σ := by
  funext σ
  simp only [transpositionLaplacian, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem transpositionLaplacian_sum {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (G : ι → Equiv.Perm (Fin n) → ℝ) :
    transpositionLaplacian (fun σ => ∑ b ∈ s, a b * G b σ) =
      fun σ => ∑ b ∈ s, a b * transpositionLaplacian (G b) σ := by
  funext σ
  have e : ∀ i j : Fin n, (∑ b ∈ s, a b * G b σ) - ∑ b ∈ s, a b * G b (σ * Equiv.swap i j) =
      ∑ b ∈ s, a b * (G b σ - G b (σ * Equiv.swap i j)) := fun i j => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [transpositionLaplacian, e, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem one_mem_permsOfFinset (B : Finset (Fin n)) : (1 : Equiv.Perm (Fin n)) ∈ permsOfFinset B :=
  mem_permsOfFinset_iff'.2 fun _ _ => rfl

theorem mul_mem_permsOfFinset {B : Finset (Fin n)} {ρ π : Equiv.Perm (Fin n)}
    (hρ : ρ ∈ permsOfFinset B) (hπ : π ∈ permsOfFinset B) : ρ * π ∈ permsOfFinset B := by
  rw [mem_permsOfFinset_iff'] at hρ hπ ⊢
  intro x hx
  rw [Equiv.Perm.mul_apply, hπ x hx, hρ x hx]

theorem inv_mem_permsOfFinset {B : Finset (Fin n)} {ρ : Equiv.Perm (Fin n)}
    (hρ : ρ ∈ permsOfFinset B) : ρ⁻¹ ∈ permsOfFinset B :=
  mem_permsOfFinset_iff'.2 fun _ hx => inv_apply_of_not_mem hρ hx

theorem swap_mem_permsOfFinset {B : Finset (Fin n)} {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) :
    Equiv.swap i j ∈ permsOfFinset B := by
  rw [mem_permsOfFinset_iff']
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hi)) (fun h => hx (h ▸ hj))

theorem sum_permsOfFinset_mul_left {B : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ permsOfFinset B) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ ρ ∈ permsOfFinset B, f (π * ρ) = ∑ ρ ∈ permsOfFinset B, f ρ :=
  Finset.sum_nbij' (fun ρ => π * ρ) (fun ρ => π⁻¹ * ρ)
    (fun _ hρ => mul_mem_permsOfFinset hπ hρ)
    (fun _ hρ => mul_mem_permsOfFinset (inv_mem_permsOfFinset hπ) hρ)
    (fun ρ _ => inv_mul_cancel_left π ρ) (fun ρ _ => mul_inv_cancel_left π ρ) (fun _ _ => rfl)

theorem sum_permsOfFinset_inv {B : Finset (Fin n)} (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ ρ ∈ permsOfFinset B, f ρ⁻¹ = ∑ ρ ∈ permsOfFinset B, f ρ :=
  Finset.sum_nbij' (fun ρ => ρ⁻¹) (fun ρ => ρ⁻¹)
    (fun _ hρ => inv_mem_permsOfFinset hρ) (fun _ hρ => inv_mem_permsOfFinset hρ)
    (fun ρ _ => inv_inv ρ) (fun ρ _ => inv_inv ρ) (fun _ _ => rfl)

theorem shuffleAverage_mul_swap (B : Finset (Fin n)) (F : Equiv.Perm (Fin n) → ℝ)
    {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) (σ : Equiv.Perm (Fin n)) :
    shuffleAverage B F (σ * Equiv.swap i j) = shuffleAverage B F σ := by
  unfold shuffleAverage
  congr 1
  simp only [mul_assoc]
  exact sum_permsOfFinset_mul_left (swap_mem_permsOfFinset hi hj) fun ρ => F (σ * ρ)

theorem shuffleAverage_shuffleAverage (B : Finset (Fin n)) (F : Equiv.Perm (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    shuffleAverage B (shuffleAverage B F) σ = shuffleAverage B F σ := by
  have h : ∀ ρ ∈ permsOfFinset B, shuffleAverage B F (σ * ρ) = shuffleAverage B F σ := by
    intro ρ hρ
    unfold shuffleAverage
    congr 1
    simp only [mul_assoc]
    exact sum_permsOfFinset_mul_left hρ fun π => F (σ * π)
  rw [shuffleAverage, Finset.sum_congr rfl h, Finset.sum_const, card_perms_of_finset,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (factorial_card_ne_zero B), one_mul]

theorem shuffleAverage_sub (B : Finset (Fin n)) (F G : Equiv.Perm (Fin n) → ℝ) :
    shuffleAverage B (fun σ => F σ - G σ) =
      fun σ => shuffleAverage B F σ - shuffleAverage B G σ := by
  funext σ
  simp only [shuffleAverage, Finset.sum_sub_distrib, mul_sub]

theorem dotProduct_shuffleAverage_comm (B : Finset (Fin n)) (F G : Equiv.Perm (Fin n) → ℝ) :
    F ⬝ᵥ shuffleAverage B G = shuffleAverage B F ⬝ᵥ G := by
  have key : ∀ ρ : Equiv.Perm (Fin n), ∑ σ, F σ * G (σ * ρ) = ∑ σ, F (σ * ρ⁻¹) * G σ := by
    intro ρ
    rw [← Equiv.sum_comp (Equiv.mulRight ρ⁻¹)]
    simp only [Equiv.coe_mulRight, inv_mul_cancel_right]
  have lhs : F ⬝ᵥ shuffleAverage B G =
      ((B.card.factorial : ℝ))⁻¹ * ∑ ρ ∈ permsOfFinset B, ∑ σ, F σ * G (σ * ρ) := by
    simp only [dotProduct, shuffleAverage, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have rhs : shuffleAverage B F ⬝ᵥ G =
      ((B.card.factorial : ℝ))⁻¹ * ∑ ρ ∈ permsOfFinset B, ∑ σ, F (σ * ρ) * G σ := by
    simp only [dotProduct, shuffleAverage, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [lhs, rhs, Finset.sum_congr rfl fun ρ _ => key ρ]
  congr 1
  exact sum_permsOfFinset_inv fun ρ => ∑ σ, F (σ * ρ) * G σ

theorem sum_sum_mul_swap_mul (F : Equiv.Perm (Fin n) → ℝ) (σ ρ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j, F (σ * Equiv.swap i j * ρ) = ∑ i, ∑ j, F (σ * ρ * Equiv.swap i j) := by
  rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.swap_apply_apply]
  congr 1
  group

theorem transpositionLaplacian_shuffleAverage (B : Finset (Fin n)) (F : Equiv.Perm (Fin n) → ℝ) :
    transpositionLaplacian (shuffleAverage B F) =
      shuffleAverage B (transpositionLaplacian F) := by
  funext σ
  have e : ∀ i j : Fin n,
      shuffleAverage B F σ - shuffleAverage B F (σ * Equiv.swap i j) =
        ∑ ρ ∈ permsOfFinset B, ((B.card.factorial : ℝ))⁻¹ *
          (F (σ * ρ) - F (σ * Equiv.swap i j * ρ)) := fun i j => by
    rw [shuffleAverage, shuffleAverage, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have lhs : transpositionLaplacian (shuffleAverage B F) σ =
      ∑ ρ ∈ permsOfFinset B, ∑ i, ∑ j, ((B.card.factorial : ℝ))⁻¹ *
        (F (σ * ρ) - F (σ * Equiv.swap i j * ρ)) := by
    simp only [transpositionLaplacian, e]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  have rhs : shuffleAverage B (transpositionLaplacian F) σ =
      ∑ ρ ∈ permsOfFinset B, ∑ i, ∑ j, ((B.card.factorial : ℝ))⁻¹ *
        (F (σ * ρ) - F (σ * ρ * Equiv.swap i j)) := by
    simp only [shuffleAverage, transpositionLaplacian, Finset.mul_sum]
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_sum_mul_swap_mul]

theorem transpositionEnergy_add_of_invariant (G P : Equiv.Perm (Fin n) → ℝ) (i j : Fin n)
    (hP : ∀ σ, P (σ * Equiv.swap i j) = P σ) :
    transpositionEnergy (fun σ => G σ + P σ) i j = transpositionEnergy G i j := by
  unfold transpositionEnergy
  have h1 : ∑ σ, P σ * G (σ * Equiv.swap i j) = ∑ σ, P σ * G σ := by
    rw [sum_mul_comp_mul_swap]
    simp only [hP]
  have e : ∀ σ, (G σ + P σ) * ((G σ + P σ) - (G (σ * Equiv.swap i j) + P (σ * Equiv.swap i j))) =
      G σ * (G σ - G (σ * Equiv.swap i j)) + (P σ * G σ - P σ * G (σ * Equiv.swap i j)) := by
    intro σ
    rw [hP σ]
    ring
  rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1,
    sub_self, add_zero]

theorem blockEnergy_sub_shuffleAverage (F : Equiv.Perm (Fin n) → ℝ) (B : Finset (Fin n)) :
    blockEnergy (fun σ => F σ - shuffleAverage B F σ) B = blockEnergy F B := by
  unfold blockEnergy
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have h := transpositionEnergy_add_of_invariant (fun σ => F σ - shuffleAverage B F σ)
    (shuffleAverage B F) i j (shuffleAverage_mul_swap B F hi hj)
  simp only [sub_add_cancel] at h
  exact h.symm

theorem blockEnergy_univ_sub_shuffleAverage (F : Equiv.Perm (Fin n) → ℝ) (B : Finset (Fin n)) :
    blockEnergy (fun σ => F σ - shuffleAverage B F σ) univ =
      F ⬝ᵥ transpositionLaplacian (fun σ => F σ - shuffleAverage B F σ) := by
  set G : Equiv.Perm (Fin n) → ℝ := fun σ => F σ - shuffleAverage B F σ with hG
  have hPG : shuffleAverage B G = 0 := by
    rw [hG, shuffleAverage_sub]
    funext σ
    rw [shuffleAverage_shuffleAverage, sub_self]
    rfl
  have hQ0 : transpositionLaplacian (0 : Equiv.Perm (Fin n) → ℝ) = 0 := by
    funext σ
    simp [transpositionLaplacian]
  have hcross : shuffleAverage B F ⬝ᵥ transpositionLaplacian G = 0 := by
    rw [dotProduct_comm, dotProduct_shuffleAverage_comm, ← transpositionLaplacian_shuffleAverage,
      hPG, hQ0, zero_dotProduct]
  have hsplit : G ⬝ᵥ transpositionLaplacian G =
      F ⬝ᵥ transpositionLaplacian G - shuffleAverage B F ⬝ᵥ transpositionLaplacian G := by
    rw [← sub_dotProduct]
    rfl
  rw [blockEnergy_univ, hsplit, hcross, sub_zero]

theorem shuffleAverage_empty (F : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    shuffleAverage ∅ F σ = F σ := by
  have h : permsOfFinset (∅ : Finset (Fin n)) = {1} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨one_mem_permsOfFinset ∅, fun ρ hρ => ?_⟩
    exact Equiv.ext fun x => mem_permsOfFinset_iff'.1 hρ x (Finset.notMem_empty x)
  rw [shuffleAverage, h, Finset.sum_singleton, mul_one, Finset.card_empty, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul]

theorem weighted_blockEnergy_le (F : Equiv.Perm (Fin n) → ℝ) (B : Finset (Fin n)) {a : ℝ}
    (ha : 0 ≤ a) :
    a / B.card * blockEnergy F B * n ≤
      a * (F ⬝ᵥ transpositionLaplacian (fun σ => F σ - shuffleAverage B F σ)) := by
  rcases B.eq_empty_or_nonempty with hB | hB
  · subst hB
    have e : (fun σ => F σ - shuffleAverage ∅ F σ) = 0 := by
      funext σ
      rw [shuffleAverage_empty, sub_self]
      rfl
    have hQ0 : transpositionLaplacian (0 : Equiv.Perm (Fin n) → ℝ) = 0 := by
      funext σ
      simp [transpositionLaplacian]
    rw [e, hQ0, dotProduct_zero]
    simp [blockEnergy]
  · have h := blockEnergy_mul_le (fun σ => F σ - shuffleAverage B F σ) hB
    rw [blockEnergy_sub_shuffleAverage, blockEnergy_univ_sub_shuffleAverage] at h
    have hc : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.2 hB
    have e : a / B.card * blockEnergy F B * n = a / B.card * (blockEnergy F B * n) := by ring
    rw [e]
    calc a / B.card * (blockEnergy F B * n)
        ≤ a / B.card * ((F ⬝ᵥ transpositionLaplacian (fun σ => F σ - shuffleAverage B F σ)) *
            B.card) := mul_le_mul_of_nonneg_left h (div_nonneg ha hc.le)
      _ = _ := by field_simp

end

end B0167
