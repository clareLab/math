module

public import B0027.Compose

@[expose] public section

namespace B0027
open Finset B0023 B0023.Statements B0027.Statements

private def leader (s : Sample Bool Bool) : Bool :=
  if s false = ∅ then true else if s true = ∅ then false
  else decide (false ∈ s false ↔ false ∈ s true)

private def small_keep (s : Sample Bool Bool) (i : Bool) :=
  if i = leader s then s i else ∅

private def small_read (s : Sample Bool Bool) (i : Bool) : Bool :=
  let a := decide (false ∈ s (leader s))
  if leader s || !i then a else !a

private theorem two_by_two : Nonempty (StrongScheme Bool Bool 1) := by
  have check : ∀ s : Sample Bool Bool, Possible s →
      (∀ i, small_keep s i ⊆ s i) ∧ (∀ i, small_read s i ∉ s i) ∧
      (∀ t : Sample Bool Bool, (∀ i, small_keep s i ⊆ t i) → (∀ i, t i ⊆ s i) →
        ∀ i, small_read s i = small_read t i) ∧
      (small_keep s true).card + (small_keep s false).card ≤ 1 := by
    unfold Possible
    decide +kernel
  have same : ∀ s : Sample Bool Bool, Possible s →
      ∀ t : Sample Bool Bool, (∀ i, small_keep s i ⊆ t i) → (∀ i, t i ⊆ s i) →
        ∀ i, small_keep t i ⊆ small_keep s i ∧ small_keep s i ⊆ small_keep t i := by
    unfold Possible
    decide +kernel
  exact ⟨⟨⟨small_keep, small_read,
    ⟨fun s h => (check s h).1, fun s h => (check s h).2.1,
     fun s t h l r => funext ((check s h).2.2.1 t l r)⟩,
    fun s h => by rw [Fintype.sum_bool]; exact (check s h).2.2.2⟩,
    fun s t h l r => funext fun i =>
      Subset.antisymm (same s h t l r i).1 (same s h t l r i).2⟩⟩

private theorem pair_upper (n : ℕ) (pos : 0 < n) :
    Nonempty (StrongScheme Bool (Fin n) (n-1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases odd : n % 2 = 1
    · have eq : Fintype.card Bool * (n/2) = n-1 := by rw [Fintype.card_bool]; omega
      rw [← eq]
      exact odd_strong _ odd
    obtain ⟨outer⟩ := two_by_two
    obtain ⟨inner⟩ := ih (n/2) (by omega) (by omega)
    obtain ⟨both⟩ := compose_strong outer inner
    let _ : NeZero n := ⟨pos.ne'⟩
    have sz : Fintype.card (Fin n) = Fintype.card (Bool × Fin (n/2)) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      omega
    have eq : 1 * Fintype.card (Fin (n/2)) + (n/2 - 1) = n - 1 := by
      rw [Fintype.card_fin]; omega
    rw [← eq]
    exact restrict_strong (Fintype.equivOfCardEq sz).toEmbedding both

theorem pair_strong (n : ℕ) [NeZero n] : Nonempty (StrongScheme Bool (Fin n) (n-1)) :=
  pair_upper n (Nat.pos_of_ne_zero (NeZero.ne n))

theorem single_strong (n : ℕ) [NeZero n] : Nonempty (StrongScheme Unit (Fin n) (n/2)) := by
  let m := 2*(n/2)+1
  obtain ⟨C⟩ := odd_strong Unit (n := m) (by unfold m; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin m) by
      simp only [Fintype.card_fin]; unfold m; omega)
  obtain ⟨D⟩ := restrict_strong e C
  have fit : Fintype.card Unit * (m / 2) ≤ n/2 := by
    rw [Fintype.card_unit]; unfold m; omega
  exact ⟨D.relax fit⟩

end B0027
