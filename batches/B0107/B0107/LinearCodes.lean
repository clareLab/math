module

public import B0107.SideInformation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

universe u

namespace B0107

open Finset

section LowerBound

variable {F : Type*} [Field F] {k b ℓ : ℕ}

def oddOffsetSelection (i : Coordinate k) (σ : Fin k → ZMod 2) :
    (Point k → Fin b → F) →ₗ[F] Message k (Fin b → F) where
  toFun u x j := if j = i ∧ oddOffsetRestriction i x = σ then u x else 0
  map_add' u u' := by
    funext x j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a u := by
    funext x j
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem sum_oddOffsetSelection (y : Point k) (u : Point k → Fin b → F) (x : Point k)
    (j : Coordinate k) :
    (∑ i, oddOffsetSelection (F := F) i (oddOffsetRestriction i y) u) x j =
      if oddOffsetRestriction j x = oddOffsetRestriction j y then u x else 0 := by
  have h1 : (∑ i, oddOffsetSelection (F := F) i (oddOffsetRestriction i y) u) x j =
      ∑ i, oddOffsetSelection (F := F) i (oddOffsetRestriction i y) u x j :=
    (congrFun (Finset.sum_apply x univ _) j).trans (Finset.sum_apply j univ _)
  rw [h1]
  simp [oddOffsetSelection, ite_and]

def oddOffsetMap (E : Message k (Fin b → F) →ₗ[F] (Fin ℓ → F)) :
    (Point k → Fin b → F) →ₗ[F] (Coordinate k × (Fin k → ZMod 2) → Fin ℓ → F) :=
  LinearMap.pi fun p => E ∘ₗ oddOffsetSelection p.1 p.2

theorem oddOffsetMap_injective (E : Message k (Fin b → F) →ₗ[F] (Fin ℓ → F)) (hE : Decodable ⇑E) :
    Function.Injective (oddOffsetMap E) := by
  obtain ⟨D, hD⟩ := hE
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  funext y
  set δ : Message k (Fin b → F) := ∑ i, oddOffsetSelection i (oddOffsetRestriction i y) u with hδdef
  have hδ : E δ = 0 := by
    rw [hδdef, map_sum]
    refine sum_eq_zero fun i _ => ?_
    have := congrFun hu (i, oddOffsetRestriction i y)
    simpa [oddOffsetMap] using this
  have hS : sideInformation y δ = sideInformation y 0 := by
    have h := sideInformation_add y 0 δ u fun x i => by
      rw [hδdef, sum_oddOffsetSelection]
      exact if_congr (agreementProduct_eq_one_iff x y i).symm rfl rfl
    simpa using h
  have h1 := hD y δ
  have h0 := hD y 0
  rw [hS, hδ] at h1
  rw [map_zero, h1] at h0
  have hy : δ y 0 = u y := by
    rw [hδdef, sum_oddOffsetSelection]
    simp
  rw [← hy, h0]
  rfl

end LowerBound

theorem linear_lower_bound : Statements.LinearLowerBound.{u} := by
  intro F _ k b ℓ E hE
  have h := LinearMap.finrank_le_finrank_of_injective (oddOffsetMap_injective E hE)
  have h1 : Module.finrank F (Point k → Fin b → F) = 2 ^ (2 * k + 1) * b := by
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card,
      ZMod.card]
  have h2 : Module.finrank F (Coordinate k × (Fin k → ZMod 2) → Fin ℓ → F) =
      (2 * k + 1) * 2 ^ k * ℓ := by
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card,
      ZMod.card]
  rw [h1, h2] at h
  have h3 : 2 ^ k * (b * 2 ^ (k + 1)) ≤ 2 ^ k * ((2 * k + 1) * ℓ) :=
    calc 2 ^ k * (b * 2 ^ (k + 1)) = 2 ^ (2 * k + 1) * b := by ring
      _ ≤ (2 * k + 1) * 2 ^ k * ℓ := h
      _ = 2 ^ k * ((2 * k + 1) * ℓ) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

section UpperBound

variable (F : Type*) [Field F] (k b : ℕ)

def evenFilter (t : Fin (k + 1) → ZMod 2) : Finset (Point k) :=
  univ.filter fun x : Point k => ∀ s : Fin (k + 1), x (2 * (s : ℕ)) = t s

def evenSumBroadcast :
    Message k (Fin b → F) →ₗ[F] ((Fin (k + 1) → ZMod 2) × Fin b → F) where
  toFun z p := ∑ x ∈ evenFilter k p.1, z x 0 p.2
  map_add' z z' := by
    funext p
    simp [sum_add_distrib]
  map_smul' a z := by
    funext p
    simp [mul_sum]

variable {F k b}

theorem agreementProduct_zero_eq_zero {x y : Point k} (hxy : x ≠ y)
    (h : ∀ s : Fin (k + 1), x (2 * (s : ℕ)) = y (2 * (s : ℕ))) : agreementProduct x y 0 = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
  rcases coordinate_even_or_odd k j with ⟨s, rfl⟩ | ⟨t, ht, rfl⟩
  · exact absurd (h s) hj
  · rw [agreementProduct_eq_prod]
    exact prod_eq_zero ht (by rw [zero_add, agreement_eq]; exact ite_eq_right hj)

theorem evenSumBroadcast_decodable : Decodable ⇑(evenSumBroadcast F k b) := by
  refine ⟨fun y s e c => e (fun r => y (2 * (r : ℕ)), c) -
    ∑ x ∈ (evenFilter k fun r => y (2 * (r : ℕ))).erase y, s x 0 0 c, fun y z => ?_⟩
  funext c
  have hmem : y ∈ evenFilter k fun r => y (2 * (r : ℕ)) := by simp [evenFilter]
  have hside : ∀ x ∈ (evenFilter k fun r => y (2 * (r : ℕ))).erase y,
      sideInformation y z x 0 0 c = z x 0 c := by
    intro x hx
    obtain ⟨hxy, hx⟩ := mem_erase.1 hx
    have hv := agreementProduct_zero_eq_zero hxy (by simpa [evenFilter] using hx)
    simp [sideInformation, hv]
  change (∑ x ∈ evenFilter k fun r => y (2 * (r : ℕ)), z x 0 c) - _ = _
  rw [sum_congr rfl hside, ← add_sum_erase _ _ hmem, add_sub_cancel_right]

end UpperBound

theorem linear_upper_bound : Statements.LinearUpperBound.{u} :=
  fun F _ k b => ⟨evenSumBroadcast F k b, fun _ _ _ => rfl, evenSumBroadcast_decodable⟩

end B0107
