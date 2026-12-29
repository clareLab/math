module

public import B0181.Flock.ExchangeEquations
public import B0181.Valuation.Rounding

@[expose] public section

open B0178

namespace B0181

variable {α : Type}

abbrev BasisRelations (α : Type) :=
  Set (Finset α × Finset α × Finset α × Finset α) × Set (Set (Finset α))

def basisRelations (M : Matroid α) (ν : Finset α → ℤ) : BasisRelations α :=
  ({x | ν x.1 + ν x.2.1 = ν x.2.2.1 + ν x.2.2.2}, Set.range (initialBases M ν))

variable [DecidableEq α]

def relationModule (s : BasisRelations α) : Submodule ℤ (Finset α → ℤ) where
  carrier := {μ | (∀ B C D E, (B, C, D, E) ∈ s.1 → μ B + μ C = μ D + μ E) ∧
    ∀ T ∈ s.2, ∃ d : α → ℤ, ∀ B ∈ T, ∀ i ∈ B, ∀ j ∉ B, insert j (B.erase i) ∈ T →
      exchangeDifference μ B i j = d j - d i}
  zero_mem' := ⟨by simp, fun _ _ => ⟨0, by simp [exchangeDifference]⟩⟩
  add_mem' := by
    rintro μ ρ ⟨h, h'⟩ ⟨g, g'⟩
    constructor
    · intro B C D E he
      simp only [Pi.add_apply]
      have := h B C D E he
      have := g B C D E he
      omega
    · intro T ht
      obtain ⟨d, hd⟩ := h' T ht
      obtain ⟨e, he⟩ := g' T ht
      refine ⟨d + e, fun B hb i hi j hj h => ?_⟩
      have h₁ := hd B hb i hi j hj h
      have h₂ := he B hb i hi j hj h
      simp only [exchangeDifference, Pi.add_apply] at *
      omega
  smul_mem' := by
    rintro q μ ⟨h, h'⟩
    constructor
    · intro B C D E he
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h B C D E he]
    · intro T ht
      obtain ⟨d, hd⟩ := h' T ht
      refine ⟨q • d, fun B hb i hi j hj he => ?_⟩
      have h₁ := hd B hb i hi j hj he
      unfold exchangeDifference at h₁ ⊢
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, h₁]

theorem mem_relationModule (M : Matroid α) (ν : Finset α → ℤ) :
    ν ∈ relationModule (basisRelations M ν) := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  rintro T ⟨a, rfl⟩
  refine ⟨a, fun B hb i hi j hj h => ?_⟩
  have he := ((mem_initialBases_iff_of_mem hb).mp h).2
  rw [sum_insert_erase_of_mem a hi hj] at he
  unfold exchangeDifference
  omega

variable {M : Matroid α} {ν μ : Finset α → ℤ}

theorem IsMatroidValuation.perturb (hν : IsMatroidValuation M ν)
    (hμ : μ ∈ relationModule (basisRelations M ν)) {q m : ℤ} (hm : 0 < m)
    (hq : 2 * m ≤ q) (hb : ∀ B C, μ C - μ B ≤ m) :
    IsMatroidValuation M (fun B => q * ν B + μ B) := by
  intro B C hB hC i hi
  obtain ⟨j, hj, h₁, h₂, h⟩ := hν B C hB hC i hi
  refine ⟨j, hj, h₁, h₂, ?_⟩
  let D := insert j (B.erase i)
  let E := insert i (C.erase j)
  change q * ν D + μ D + (q * ν E + μ E) ≤ q * ν B + μ B + (q * ν C + μ C)
  rcases h.eq_or_lt with he | hl
  · have H := hμ.1 D E B C he
    have H' : q * ν D + q * ν E = q * ν B + q * ν C := by rw [← mul_add, ← mul_add, he]
    omega
  · have H := mul_le_mul_of_nonneg_left (show ν D + ν E + 1 ≤ ν B + ν C from hl)
      (show 0 ≤ q by omega)
    rw [mul_add, mul_one, mul_add, mul_add] at H
    have := hb B D
    have := hb C E
    omega

end B0181
