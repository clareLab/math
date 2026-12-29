module

public import B0181.Valuation.Dilation

@[expose] public section

open B0178

namespace B0181

variable {α : Type} [Fintype α]

theorem exists_shift_mod (a : α → ℤ) {m q : ℤ} (hm : 0 < m)
    (hq : (Fintype.card α + 1 : ℤ) * m ≤ q) :
    ∃ c : ℤ, ∀ i, m ≤ (a i + c) % q := by
  by_contra! h
  let n := Fintype.card α
  choose i hi using fun j : Fin (n + 1) => h (j.val * m)
  have hpos : 0 < q := lt_of_lt_of_le (mul_pos (by omega) hm) hq
  have inj (j k : Fin (n + 1)) (hjk : j < k) : i j ≠ i k := by
    intro he
    have hj := hi j
    rw [he] at hj
    have h₁ : (j.val : ℤ) + 1 ≤ k.val := by omega
    have h₂ : (k.val : ℤ) - j.val + 1 ≤ Fintype.card α + 1 := by unfold n at *; omega
    have h₃ := mul_le_mul_of_nonneg_right h₁ hm.le
    have h₄ := (mul_le_mul_of_nonneg_right h₂ hm.le).trans hq
    rw [add_mul, one_mul] at h₃
    rw [add_mul, sub_mul, one_mul] at h₄
    let x := a (i k) + j.val * m
    let d := (k.val : ℤ) * m - j.val * m
    have h₅ : m ≤ x % q + d := by
      have := Int.emod_nonneg x hpos.ne'
      unfold d
      omega
    have h₆ : x % q + d < q := by unfold x d; omega
    have h₇ : (x + d) % q = x % q + d := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) h₆]
    have h₈ : x + d = a (i k) + k.val * m := by unfold x d; omega
    rw [h₈] at h₇
    exact (hi k).not_ge (h₇.symm ▸ h₅)
  have H : Function.Injective i := fun j k he =>
    le_antisymm (le_of_not_gt fun h => inj k j h he.symm) (le_of_not_gt fun h => inj j k h he)
  have := Fintype.card_le_of_injective i H
  rw [Fintype.card_fin] at this
  exact Nat.not_succ_le_self n this

variable [DecidableEq α] {M : Matroid α} {ν μ : Finset α → ℤ}

theorem exists_initialBases_subset (hν : IsMatroidValuation M ν)
    {m q : ℤ} (hm : 0 < m) (hq : (Fintype.card α + 1 : ℤ) * m ≤ q)
    (hμ : ∀ B C, μ C - μ B ≤ m) (a : α → ℤ) :
    ∃ b, initialBases M (fun B => q * ν B + μ B) a ⊆ initialBases M ν b := by
  have hpos : 0 < q := lt_of_lt_of_le (mul_pos (by omega) hm) hq
  obtain ⟨c, hc⟩ := exists_shift_mod a hm hq
  refine ⟨fun i => (a i + c) / q, fun B hb => ?_⟩
  apply mem_initialBases_of_forall_exchange hν _ hb.1
  intro i hi j hj h
  let C := insert j (B.erase i)
  have he : a j - a i ≤ q * ν C + μ C - (q * ν B + μ B) := exchange_cost_le hb hi hj h
  have hdiv : (a j + c) / q ≤ ν C - ν B + (a i + c) / q := by
    have h₁ := Int.emod_lt_of_pos (a i + c) hpos
    have h₂ := Int.emod_add_mul_ediv (a i + c) q
    have h₃ := Int.emod_add_mul_ediv (a j + c) q
    have h₄ := hc j
    have h₅ := hμ B C
    by_contra! hn
    have h₆ := mul_le_mul_of_nonneg_left (show ν C - ν B + (a i + c) / q + 1 ≤
      (a j + c) / q by omega) hpos.le
    rw [mul_add, mul_one, mul_add, mul_sub] at h₆
    omega
  rw [sum_insert_erase_of_mem _ hi hj]
  unfold C at hdiv
  omega

end B0181
