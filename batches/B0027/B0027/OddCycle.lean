module

public import B0027.Strong

@[expose] public section

namespace B0027
open Finset B0023 B0023.Statements B0027.Statements

variable {n : ℕ}

private def IsAlternating (s r : Finset (Fin n)) :=
  ∀ x, x ∈ r ↔ x ∈ s ∧ finRotate n x ∉ r

private theorem exists_iterate_eq (x y : Fin n) : ∃ t : ℕ, (finRotate n)^[t] x = y := by
  let _ := x.neZero
  refine ⟨(y-x).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]

private theorem exists_isAlternating (s : Finset (Fin n)) (hs : ∃ x, x ∉ s) :
    ∃ r, IsAlternating s r := by
  obtain ⟨y, hy⟩ := hs
  have stop (x : Fin n) : ∃ t : ℕ, (finRotate n)^[t] x ∉ s := by
    obtain ⟨t, h⟩ := exists_iterate_eq x y
    exact ⟨t, by rwa [h]⟩
  let dist (x : Fin n) := Nat.find (stop x)
  have succ (x : Fin n) (hx : x ∈ s) :
      dist x = dist (finRotate n x) + 1 := by
    apply (Nat.find_eq_iff (stop x)).mpr
    constructor
    · rw [Function.iterate_succ_apply]
      exact Nat.find_spec (stop _)
    · rintro (_|m) lt
      · simpa using hx
      rw [Function.iterate_succ_apply]
      exact Nat.find_min (stop _) (Nat.lt_of_succ_lt_succ lt)
  refine ⟨univ.filter (fun x => dist x % 2 = 1), fun x => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  by_cases hx : x ∈ s
  · rw [succ x hx]
    simp only [hx, true_and]
    omega
  have zero : dist x = 0 := (Nat.find_eq_zero (stop x)).mpr hx
  simp [zero, hx]

private theorem isAlternating_unique {s r q : Finset (Fin n)} (hs : ∃ x, x ∉ s)
    (a : IsAlternating s r) (b : IsAlternating s q) : r = q := by
  obtain ⟨y, hy⟩ := hs
  have around (t : ℕ) (x : Fin n) (hit : (finRotate n)^[t] x = y) : x ∈ r ↔ x ∈ q := by
    induction t generalizing x with
    | zero =>
      have : x = y := hit
      rw [this, a y, b y]
      simp [hy]
    | succ t ih =>
      rw [a x, b x, ih _ (by rwa [Function.iterate_succ_apply] at hit)]
  ext x
  obtain ⟨t, h⟩ := exists_iterate_eq x y
  exact around t x h

private theorem card_le_half {s r : Finset (Fin n)} (odd : n % 2 = 1) (rule : IsAlternating s r) :
    r.card ≤ n / 2 ∧ ∃ x, x ∉ r ∧ finRotate n x ∉ r := by
  let pred := (finRotate n).symm
  have at_prev (x : Fin n) : x ∈ r.image pred ↔ finRotate n x ∈ r := by
    constructor
    · rintro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      change finRotate n ((finRotate n).symm y) ∈ r
      rwa [Equiv.apply_symm_apply]
    intro h
    exact mem_image.mpr ⟨_, h, (finRotate n).symm_apply_apply _⟩
  have dis : Disjoint r (r.image pred) :=
    disjoint_left.mpr fun x hx h => ((rule x).mp hx).2 ((at_prev x).mp h)
  have size := card_union_of_disjoint dis
  rw [card_image_of_injective _ pred.injective] at size
  have upper := card_le_univ (r ∪ r.image pred)
  rw [Fintype.card_fin] at upper
  refine ⟨by omega, ?_⟩
  have miss := (card_lt_iff_ne_univ (r ∪ r.image pred)).mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨x, _, out⟩ := not_subset.mp (show ¬ univ ⊆ r ∪ r.image pred from
    fun h => miss (Subset.antisymm (subset_univ _) h))
  exact ⟨x, fun a => out (mem_union_left _ a), fun b => out (mem_union_right _ ((at_prev _).mpr b))⟩

theorem odd_strong (I : Type) [Fintype I] (odd : n % 2 = 1) :
    Nonempty (StrongScheme I (Fin n) (Fintype.card I * (n / 2))) := by
  classical
  have pos : 0 < n := by omega
  have select (s : Finset (Fin n)) :
      ∃ r : Finset (Fin n), (∃ i, i ∉ s) → IsAlternating s r := by
    by_cases h : ∃ i, i ∉ s
    · obtain ⟨r, rule⟩ := exists_isAlternating s h
      exact ⟨r, fun _ => rule⟩
    exact ⟨∅, fun e => (h e).elim⟩
  choose mark rule using select
  have pick (r : Finset (Fin n)) :
      ∃ x : Fin n, (∃ s, IsAlternating s r) → x ∉ r ∧ finRotate n x ∉ r := by
    by_cases yes : ∃ s, IsAlternating s r
    · obtain ⟨x, h⟩ := (card_le_half odd yes.choose_spec).2
      exact ⟨x, fun _ => h⟩
    exact ⟨⟨0, pos⟩, fun e => (yes e).elim⟩
  choose out good using pick
  have fix (s t : Sample I (Fin n)) (hs : Possible s) (keep : ∀ i, mark (s i) ⊆ t i)
      (sub : ∀ i, t i ⊆ s i) : (fun i => mark (t i)) = fun i => mark (s i) := by
    funext i
    have small : ∃ x, x ∉ t i := by
      obtain ⟨x, h⟩ := hs i
      exact ⟨x, fun e => h (sub i e)⟩
    apply isAlternating_unique small (rule _ small)
    intro x
    exact ⟨fun h => ⟨keep i h, ((rule _ (hs i) x).mp h).2⟩,
      fun h => (rule _ (hs i) x).mpr ⟨sub i h.1, h.2⟩⟩
  refine ⟨⟨⟨fun s i => mark (s i), fun s i => out (mark (s i)), ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact fun s l i x h => ((rule _ (l i) x).mp h).1
  · intro s l i h
    obtain ⟨a, b⟩ := good _ ⟨_, rule _ (l i)⟩
    exact a ((rule _ (l i) _).mpr ⟨h, b⟩)
  · intro s t hs keep sub
    funext i
    exact congrArg out (congrFun (fix s t hs keep sub) i).symm
  · intro s l
    simpa using sum_le_card_nsmul (univ : Finset I) (fun i => (mark (s i)).card) (n/2)
      (fun i _ => (card_le_half odd (rule _ (l i))).1)
  · exact fix

end B0027
