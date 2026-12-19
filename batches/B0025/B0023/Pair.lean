module

public import B0023.Compose

@[expose] public section

namespace B0023
open Finset Statements

private def leader (s : Sample Bool Bool) : Bool :=
  if s false = ∅ then true else if s true = ∅ then false
  else decide (false ∈ s false ↔ false ∈ s true)

private def small_keep (s : Sample Bool Bool) (i : Bool) :=
  if i = leader s then s i else ∅

private def small_read (s : Sample Bool Bool) (i : Bool) : Bool :=
  let a := decide (false ∈ s (leader s))
  if leader s || !i then a else !a

private theorem two_by_two : Nonempty (Scheme Bool Bool 1) := by
  have check : ∀ s : Sample Bool Bool, Possible s →
      (∀ i, small_keep s i ⊆ s i) ∧ (∀ i, small_read s i ∉ s i) ∧
      (∀ t : Sample Bool Bool, (∀ i, small_keep s i ⊆ t i) → (∀ i, t i ⊆ s i) →
        ∀ i, small_read s i = small_read t i) ∧
      (small_keep s true).card + (small_keep s false).card ≤ 1 := by
    unfold Possible
    decide +kernel
  exact ⟨⟨small_keep, small_read,
    ⟨fun s h => (check s h).1, fun s h => (check s h).2.1,
     fun s t h l r => funext ((check s h).2.2.1 t l r)⟩,
    fun s h => by rw [Fintype.sum_bool]; exact (check s h).2.2.2⟩⟩

private theorem pair_upper (n : ℕ) (pos : 0 < n) :
    Nonempty (Scheme Bool (Fin n) (n-1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases odd : n % 2 = 1
    · have eq : Fintype.card Bool * (n/2) = n-1 := by rw [Fintype.card_bool]; omega
      rw [← eq]
      exact odd_scheme _ odd
    obtain ⟨outer⟩ := two_by_two
    obtain ⟨inner⟩ := ih (n/2) (by omega) (by omega)
    obtain ⟨both⟩ := compose outer inner
    let _ : NeZero n := ⟨pos.ne'⟩
    have sz : Fintype.card (Fin n) = Fintype.card (Bool × Fin (n/2)) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      omega
    have eq : 1 * Fintype.card (Fin (n/2)) + (n/2 - 1) = n - 1 := by
      rw [Fintype.card_fin]; omega
    rw [← eq]
    exact restrict (Fintype.equivOfCardEq sz).toEmbedding both

theorem pair_iff (n k : ℕ) [NeZero n] :
    Nonempty (Scheme Bool (Fin n) k) ↔ n-1 ≤ k := by
  constructor
  · rintro ⟨C⟩
    have le := C.safe.lower C.bound
    rw [Fintype.card_bool, Fintype.card_fin] at le
    omega
  · intro le
    obtain ⟨C⟩ := pair_upper n (Nat.pos_of_ne_zero (NeZero.ne n))
    exact ⟨⟨C.keep, C.answer, C.safe, fun s h => (C.bound s h).trans le⟩⟩

theorem single_iff (n k : ℕ) [NeZero n] :
    Nonempty (Scheme Unit (Fin n) k) ↔ n/2 ≤ k := by
  constructor
  · rintro ⟨C⟩
    have le := C.safe.lower C.bound
    simp only [Fintype.card_unit, Fintype.card_fin] at le
    omega
  · intro le
    let m := 2*(n/2)+1
    obtain ⟨C⟩ := odd_scheme Unit (n := m) (by unfold m; omega)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card (Fin m) by
        simp only [Fintype.card_fin]; unfold m; omega)
    obtain ⟨D⟩ := restrict e C
    have fit : Fintype.card Unit * (m / 2) ≤ k := by
      rw [Fintype.card_unit]; unfold m; omega
    exact ⟨⟨D.keep, D.answer, D.safe, fun s h => (D.bound s h).trans fit⟩⟩

end B0023
