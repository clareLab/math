import B0003.Gadget.Gates

namespace B0003

open Statements

variable {n : ℕ} (F : CNF) (s x : Fin n → Bool)

theorem side_def (m : ℕ) : side n m = 1 + n + m + n + 3 * (n - 1) := rfl

theorem sideVal_zero : sideVal n F s x 0 = false := by simp [sideVal]

theorem sideVal_input {i : ℕ} (h : i < n) : sideVal n F s x (1 + i) = ext x i := by
  simp [sideVal, h]

theorem sideVal_clause {j : ℕ} (h : j < F.length) :
    sideVal n F s x (1 + (n + j)) = orTwo (ext x) (F.getD j []) := by
  simp only [sideVal]; split_ifs <;> first | omega | (congr 2; omega)

theorem sideVal_term {i : ℕ} (h : i < n) :
    sideVal n F s x (1 + (n + (F.length + i))) = (ext s i && ext x i) := by
  simp only [sideVal]; split_ifs <;> first | omega | (congr <;> omega)

theorem sideVal_term' {i : ℕ} (h : i + 1 < n) :
    sideVal n F s x (2 + (n + (F.length + i))) = (ext s (i + 1) && ext x (i + 1)) := by
  simp only [sideVal]; split_ifs <;> first | omega | (congr <;> omega)

theorem sideVal_hi {i : ℕ} :
    sideVal n F s x (1 + (2 * n + (F.length + 3 * i))) =
      (pre s x (i + 1) || (ext s (i + 1) && ext x (i + 1))) := by
  simp only [sideVal]; split_ifs <;> first | omega | (congr <;> omega)

theorem sideVal_lo {i : ℕ} :
    sideVal n F s x (2 + (2 * n + (F.length + 3 * i))) =
      (pre s x (i + 1) && (ext s (i + 1) && ext x (i + 1))) := by
  simp only [sideVal]; split_ifs <;> first | omega | (congr <;> omega)

theorem sideVal_sum {i : ℕ} :
    sideVal n F s x (3 + (2 * n + (F.length + 3 * i))) = pre s x (i + 2) := by
  simp only [sideVal]; split_ifs <;> first | omega | (congr 1; omega)

theorem accIdx_offset (o m i : ℕ) : accIdx o n m i = o + accIdx 0 n m i := by
  simp only [accIdx]; split_ifs <;> omega

theorem accIdx_succ (o m i : ℕ) : accIdx o n m (i + 1) = o + 3 + 2 * n + m + 3 * i := by
  simp [accIdx]; omega

theorem accIdx_lt {m i : ℕ} (h : i < n) : accIdx 0 n m i < side n m := by
  simp only [accIdx, side_def]; split_ifs <;> omega

theorem sideVal_acc {i : ℕ} (h : i < n) :
    sideVal n F s x (accIdx 0 n F.length i) = pre s x (i + 1) := by
  rcases i with _ | k
  · have := sideVal_term F s x (i := 0) h; simp_all [accIdx, pre, Nat.add_assoc]
  · rw [accIdx_succ]; simpa [Nat.add_assoc] using sideVal_sum F s x (i := k)

theorem side_cases {m k : ℕ} (hk : k < side n m) :
    k = 0 ∨ (∃ i < n, k = 1 + i) ∨ (∃ j < m, k = 1 + (n + j)) ∨ (∃ i < n, k = 1 + (n + (m + i))) ∨
      (∃ i, i + 1 < n ∧ (k = 1 + (2 * n + (m + 3 * i)) ∨ k = 2 + (2 * n + (m + 3 * i)) ∨
        k = 3 + (2 * n + (m + 3 * i)))) := by
  rw [side_def] at hk
  exact if h0 : k = 0 then .inl h0
    else if h1 : k < 1 + n then .inr (.inl ⟨k - 1, by omega, by omega⟩)
    else if h2 : k < 1 + n + m then .inr (.inr (.inl ⟨k - 1 - n, by omega, by omega⟩))
    else if h3 : k < 1 + 2 * n + m then
      .inr (.inr (.inr (.inl ⟨k - 1 - n - m, by omega, by omega⟩)))
    else .inr (.inr (.inr (.inr ⟨(k - (1 + 2 * n + m)) / 3, by omega, by omega⟩)))

end B0003
