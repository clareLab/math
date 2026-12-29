module

public import B0178.Valuation.Initial

@[expose] public section

noncomputable section

namespace B0178

variable {α R : Type} [DecidableEq α] [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {M : Matroid α} {ν : Finset α → R}

omit [IsOrderedAddMonoid R] in
theorem exchange_of_forall_ne (hν : IsMatroidValuation M ν) {X Y : Finset α}
    (hX : M.IsBase ↑X) (hY : M.IsBase ↑Y) {x y₀ : α} (hx : x ∈ X) (hxY : x ∉ Y)
    (hforced : ∀ y ∈ Y, y ∉ X → y ≠ y₀ →
      ¬ (M.IsBase ↑(insert y (X.erase x)) ∧ M.IsBase ↑(insert x (Y.erase y)))) :
    y₀ ∈ Y ∧ y₀ ∉ X ∧ M.IsBase ↑(insert y₀ (X.erase x)) ∧ M.IsBase ↑(insert x (Y.erase y₀)) ∧
      ν (insert y₀ (X.erase x)) + ν (insert x (Y.erase y₀)) ≤ ν X + ν Y := by
  obtain ⟨y, hy, h1, h2, h3⟩ := hν X Y hX hY x (Finset.mem_sdiff.2 ⟨hx, hxY⟩)
  rw [Finset.mem_sdiff] at hy
  by_cases hyy : y = y₀
  · subst hyy
    exact ⟨hy.1, hy.2, h1, h2, h3⟩
  · exact (hforced y hy.1 hy.2 hyy ⟨h1, h2⟩).elim

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem insert_erase_erase_eq {Q : Finset α} {R' y : α} (hR : R' ∈ Q) (hy : y ≠ R') :
    insert R' ((Q.erase R').erase y) = Q.erase y := by
  rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨hy.symm, hR⟩)]

omit [IsOrderedAddMonoid R] in
theorem exists_le_of_circuit (hν : IsMatroidValuation M ν) {B Q : Finset α} {j r e : α}
    (hrQ : r ∈ Q) (her : e ≠ r) (hr : M.IsBase ↑(insert r (B.erase j)))
    (he : ¬ M.IsBase ↑(Q.erase e)) (hQr : M.IsBase ↑(Q.erase r)) (hrB : r ∉ B.erase j) :
    ∃ s ∈ Q, s ≠ r ∧ s ≠ e ∧ s ∉ B.erase j ∧ M.IsBase ↑(insert s (B.erase j)) ∧
      M.IsBase ↑(Q.erase s) ∧
      ν (insert s (B.erase j)) + ν (Q.erase s) ≤ ν (insert r (B.erase j)) + ν (Q.erase r) := by
  obtain ⟨s, hs, h1, h2, h3⟩ := hν (insert r (B.erase j)) (Q.erase r) hr hQr r
    (Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, Finset.notMem_erase _ _⟩)
  rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or] at hs
  obtain ⟨⟨hsr, hsQ⟩, hsr', hsB⟩ := hs
  rw [Finset.erase_insert hrB] at h1 h3
  rw [insert_erase_erase_eq hrQ hsr] at h2 h3
  refine ⟨s, hsQ, hsr, ?_, hsB, h1, h2, h3⟩
  rintro rfl
  exact he h2

omit [IsOrderedAddMonoid R] in
theorem eq_of_circuit (hν : IsMatroidValuation M ν) {B Q : Finset α} {j r s e t : α}
    (hQ : ∀ y ∈ Q, y = e ∨ y = r ∨ y = s ∨ y = t) (hrQ : r ∈ Q) (hsQ : s ∈ Q) (her : e ≠ r)
    (hes : e ≠ s) (hrs : r ≠ s) (hr : M.IsBase ↑(insert r (B.erase j)))
    (hs : M.IsBase ↑(insert s (B.erase j))) (ht : ¬ M.IsBase ↑(insert t (B.erase j)))
    (he : ¬ M.IsBase ↑(Q.erase e)) (hQr : M.IsBase ↑(Q.erase r)) (hQs : M.IsBase ↑(Q.erase s))
    (hrB : r ∉ B.erase j) (hsB : s ∉ B.erase j) :
    ν (insert r (B.erase j)) + ν (Q.erase r) = ν (insert s (B.erase j)) + ν (Q.erase s) := by
  have key : ∀ {r s : α}, r ∈ Q → s ∈ Q → e ≠ r → r ≠ s →
      (∀ y ∈ Q, y = e ∨ y = r ∨ y = s ∨ y = t) → M.IsBase ↑(insert r (B.erase j)) →
      M.IsBase ↑(Q.erase r) → r ∉ B.erase j →
      ν (insert s (B.erase j)) + ν (Q.erase s) ≤ ν (insert r (B.erase j)) + ν (Q.erase r) := by
    intro r s hrQ hsQ her hrs hQ hr hQr hrB
    obtain ⟨y, hyQ, hyr, hye, -, hyB, -, hle⟩ := exists_le_of_circuit hν hrQ her hr he hQr hrB
    rcases hQ y hyQ with rfl | rfl | rfl | rfl
    · exact (hye rfl).elim
    · exact (hyr rfl).elim
    · exact hle
    · exact (ht hyB).elim
  refine le_antisymm (key hsQ hrQ hes hrs.symm ?_ hs hQs hsB) (key hrQ hsQ her hrs hQ hr hQr hrB)
  intro y hy
  rcases hQ y hy with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

end B0178
