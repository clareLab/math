module

public import B0040.Statements.CubeSystem

@[expose] public section

namespace B0040

variable {p : ℕ}

theorem ne_of_card_ne {a b : Co p} (h : a.card ≠ b.card) : a ≠ b := fun e => h (congrArg _ e)

theorem two_le_choose {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ n) : 2 ≤ n.choose i := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have := Nat.choose_pos (show i ≤ n by omega)
  have := Nat.choose_pos (show i + 1 ≤ n by omega)
  omega

theorem three_le_choose {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    3 ≤ n.choose k := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.choose_zero_right, Nat.choose_one_right]
    omega
  · have := two_le_choose (n := n) (i := j) hj (by omega)
    have := Nat.choose_pos (show j + 1 ≤ n by omega)
    omega

theorem exists_avoid (hp : 3 ≤ p) {k : ℕ} (hk : 1 ≤ k) (hkp : k + 1 ≤ p) (c d : Co p) :
    ∃ e : Co p, e.card = k ∧ e ≠ c ∧ e ≠ d := by
  have hs : 3 ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin p))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact three_le_choose hp hk hkp
  have h1 := Finset.pred_card_le_card_erase
    (s := Finset.powersetCard k (Finset.univ : Finset (Fin p))) (a := c)
  have h2 := Finset.pred_card_le_card_erase
    (s := (Finset.powersetCard k (Finset.univ : Finset (Fin p))).erase c) (a := d)
  obtain ⟨e, he⟩ : (((Finset.powersetCard k (Finset.univ : Finset (Fin p))).erase c).erase
      d).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powersetCard] at he
  exact ⟨e, he.2.2.2, he.2.1, he.1⟩

end B0040
