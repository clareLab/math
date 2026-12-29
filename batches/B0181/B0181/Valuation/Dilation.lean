module

public import B0178.Valuation.Initial

@[expose] public section

open B0178

namespace B0181

variable {α : Type} [DecidableEq α] {M : Matroid α} {ν : Finset α → ℤ}
  {q : ℤ} {a b : α → ℤ} {B : Finset α}

theorem IsMatroidValuation.dilation (hν : IsMatroidValuation M ν) (hq : 0 < q) :
    IsMatroidValuation M (fun C => q * ν C) := by
  intro B C hb hc i hi
  obtain ⟨j, hj, h₁, h₂, h⟩ := hν B C hb hc i hi
  exact ⟨j, hj, h₁, h₂, by rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left h hq.le⟩

theorem exchange_cost_le (hb : B ∈ initialBases M ν a)
    {i j : α} (hi : i ∈ B) (hj : j ∉ B) (h : M.IsBase ↑(insert j (B.erase i))) :
    a j - a i ≤ ν (insert j (B.erase i)) - ν B := by
  have he := hb.2 _ h
  rw [sum_insert_erase_of_mem a hi hj] at he
  omega

theorem initialBases_dilation_subset [Fintype α] (hν : IsMatroidValuation M ν)
    (hq : 0 < q) (a : α → ℤ) :
    initialBases M (fun C => q * ν C) a ⊆ initialBases M ν (fun i => a i / q) := by
  intro B hb
  apply mem_initialBases_of_forall_exchange hν _ hb.1
  intro i hi j hj h
  have he := exchange_cost_le hb hi hj h
  rw [← mul_sub] at he
  have hdiv : a j / q ≤ ν (insert j (B.erase i)) - ν B + a i / q := by
    rw [Int.ediv_le_iff_le_mul hq]
    have h₁ := Int.emod_lt_of_pos (a i) hq
    have h₂ := Int.emod_add_mul_ediv (a i) q
    rw [add_mul, mul_comm _ q, mul_comm _ q]
    omega
  rw [sum_insert_erase_of_mem _ hi hj]
  omega

theorem exchange_refinement (hb : B ∈ initialBases M (fun C => q * ν C) a)
    (hb' : B ∈ initialBases M ν b) {i j : α} (hi : i ∈ B) (hj : j ∉ B)
    (h : insert j (B.erase i) ∈ initialBases M ν b) :
    a j - q * b j ≤ a i - q * b i ∧
      (insert j (B.erase i) ∈ initialBases M (fun C => q * ν C) a ↔
        a j - q * b j = a i - q * b i) := by
  have he := ((mem_initialBases_iff_of_mem hb').mp h).2
  rw [sum_insert_erase_of_mem _ hi hj] at he
  have hq : q * ν (insert j (B.erase i)) - q * ν B = q * b j - q * b i := by
    rw [← mul_sub, ← mul_sub, show ν (insert j (B.erase i)) - ν B = b j - b i by omega]
  have hl := exchange_cost_le hb hi hj h.1
  rw [mem_initialBases_iff_of_mem hb, and_iff_right h.1, sum_insert_erase_of_mem _ hi hj]
  omega

end B0181
