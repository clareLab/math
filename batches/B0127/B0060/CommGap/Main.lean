module

public import B0060.CommGap.TwoByTwo

@[expose] public section

namespace B0060

open Statements
open scoped ComplexOrder

universe u

noncomputable def constM₂ : M₂ →⋆ₐ[ℂ] C(PUnit.{u + 1}, M₂) where
  toFun m := ContinuousMap.const _ m
  map_one' := ContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousMap.ext fun _ => rfl
  map_zero' := ContinuousMap.ext fun _ => rfl
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  commutes' _ := ContinuousMap.ext fun _ => rfl
  map_star' _ := ContinuousMap.ext fun _ => rfl

theorem not_splits_of_gap {σ : Signature} {X A : Struct σ} {orac : Bool}
    (har : orac = false → ∀ R, σ.arity R ≤ 2)
    (hC : ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (p : X.Dom → A.Dom → 𝒜),
      IsQHom orac X A p → maxComm p ≤ C * maxComm p ^ 2) :
    ∀ α β, IsHom X A α → IsHom X A β → ¬ Splits orac X A α β := by
  intro α β hα hβ hs
  obtain ⟨C, hC1, hCb⟩ := hC
  have hCpos : 0 < C := by linarith
  have ht0 : 0 ≤ 1 / (2 * C) := by positivity
  have ht : 1 / (2 * C) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨p, hp, hpt⟩ := family_of_splits (𝒟 := C(PUnit.{u + 1}, M₂)) hα hβ hs har constM₂.{u}
    (1 / (2 * C)) ht0 ht
  have hle := hCb _ p hp
  rw [hpt] at hle
  have h1 : C * (1 / (2 * C)) ^ 2 = 1 / (4 * C) := by
    field_simp
    ring
  have h2 : 1 / (4 * C) < 1 / (2 * C) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

theorem commGapStatement : CommGapStatement.{u} := by
  intro σ X A orac har
  have h1 : (∀ α β, IsHom X A α → IsHom X A β → ¬ Splits orac X A α β) ↔
      commIdeal orac X A = idealSq (commIdeal orac X A) := by
    constructor
    · intro hns
      exact le_antisymm (commIdeal_le_sq_of_noSplit hns har) (idealSq_le _)
    · intro hL
      exact not_splits_of_gap.{u} har (gap_of_eq_sq.{u} hL)
  refine ⟨h1, ⟨fun hns => gap_of_eq_sq.{u} (h1.mp hns), not_splits_of_gap.{u} har⟩,
    ?_⟩
  rintro ⟨α, β, hα, hβ, hs⟩ t ht0 ht
  exact family_of_splits hα hβ hs har (StarAlgHom.id ℂ M₂) t ht0 ht

end B0060
