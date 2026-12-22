module

public import B0053.Balance

@[expose] public section

namespace B0053

theorem moment_pinned {n w : ℕ} {ρ : System n} (hc : Compatible w ρ) {C : Finset (Fin n)}
    {s : Partial C} (hC : C.card ≤ w) (hp : ∀ u, ρ C u = if u = s then 1 else 0) {x : Fin n}
    (hx : x ∈ C) : moment ρ x = bitValue ℤ (s ⟨x, hx⟩) := by
  rw [moment_eq_sum hc hC hx]
  simp only [hp, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [valueAt_mem _ hx]

theorem bit_of_balance {p : ℕ} [NeZero p] [Fact p.Prime] {b : Bool}
    (h : ((bitValue ℤ b : ℤ) : ZMod p) = 1) : b = true := by
  cases b
  · simp [bitValue] at h
  · rfl

end B0053
