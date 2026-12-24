module

public import B0105.Multilinear.Parts
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

namespace B0105

open Finset Function

variable {K : Type*} [Field K] {ι V H : Type*} [DecidableEq ι] [AddCommGroup V] [Module K V]
  [AddCommGroup H] [Module K H]

def splitAtCoordinate (i : ι) (v : ι → V) (c : Finset ι × ((ι → V) → K) × K) :
    List (Finset ι × ((ι → V) → K) × K) :=
  if i ∈ c.1 then
    (c.1, c.2.1, 0) ::
      (if c.1 = {i} then [] else [(c.1.erase i, fun x => c.2.1 (update x i (v i)), c.2.2)])
  else [c]

omit [AddCommGroup V] [Module K V] in
theorem length_splitAtCoordinate_le (i : ι) (v : ι → V) (c : Finset ι × ((ι → V) → K) × K) :
    (splitAtCoordinate i v c).length ≤ 2 := by
  unfold splitAtCoordinate
  split_ifs <;> simp

theorem exists_split_conditions {I P : Finset ι} {A : (ι → V) → H} (hA : IsMultilinear K I A)
    {i : ι} (hi : i ∈ I) (l : List (Finset ι × ((ι → V) → K) × K))
    (h1 : ∀ c ∈ l, c.1.Nonempty ∧ c.1 ⊆ I ∧ IsMultilinear K c.1 c.2.1 ∧
      ((c.1 ∩ P).Nonempty → c.2.2 = 0))
    (h2 : ∃ v, ∀ c ∈ l, c.2.1 v = c.2.2) (h3 : ∀ x, (∀ c ∈ l, c.2.1 x = c.2.2) → A x = 0) :
    ∃ l' : List (Finset ι × ((ι → V) → K) × K),
      (∀ c ∈ l', c.1.Nonempty ∧ c.1 ⊆ I ∧ IsMultilinear K c.1 c.2.1 ∧
        ((c.1 ∩ insert i P).Nonempty → c.2.2 = 0)) ∧
      (∃ v, ∀ c ∈ l', c.2.1 v = c.2.2) ∧ (∀ x, (∀ c ∈ l', c.2.1 x = c.2.2) → A x = 0) ∧
      l'.length ≤ 2 * l.length := by
  obtain ⟨v, hv⟩ := h2
  refine ⟨l.flatMap (splitAtCoordinate i v), fun c' hc' => ?_, ⟨update v i 0, fun c' hc' => ?_⟩,
    fun x hx => ?_, ?_⟩
  · obtain ⟨c, hc, hc'⟩ := List.mem_flatMap.1 hc'
    obtain ⟨hJ, hJI, hδ, hν⟩ := h1 c hc
    unfold splitAtCoordinate at hc'
    split_ifs at hc' with hic hJi
    · rw [List.mem_singleton] at hc'
      subst hc'
      exact ⟨hJ, hJI, hδ, fun _ => rfl⟩
    · rw [List.mem_cons, List.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exact ⟨hJ, hJI, hδ, fun _ => rfl⟩
      · refine ⟨?_, (erase_subset i _).trans hJI, ?_, fun h => hν ?_⟩
        · show (c.1.erase i).Nonempty
          rw [nonempty_iff_ne_empty]
          intro he
          apply hJi
          rw [← insert_erase hic, he, insert_empty]
        · have h := hδ.piecewise (J := {i}) v
          simp only [piecewise_singleton] at h
          rwa [sdiff_singleton_eq_erase] at h
        · obtain ⟨j, hj⟩ := h
          simp only [mem_inter, mem_erase, mem_insert] at hj
          exact ⟨j, mem_inter.2 ⟨hj.1.2, hj.2.resolve_left hj.1.1⟩⟩
    · rw [List.mem_singleton] at hc'
      subst hc'
      refine ⟨hJ, hJI, hδ, fun h => hν ?_⟩
      obtain ⟨j, hj⟩ := h
      simp only [mem_inter, mem_insert] at hj
      exact ⟨j, mem_inter.2 ⟨hj.1, hj.2.resolve_left fun h => hic (h ▸ hj.1)⟩⟩
  · obtain ⟨c, hc, hc'⟩ := List.mem_flatMap.1 hc'
    obtain ⟨hJ, hJI, hδ, hν⟩ := h1 c hc
    unfold splitAtCoordinate at hc'
    split_ifs at hc' with hic hJi
    · rw [List.mem_singleton] at hc'
      subst hc'
      exact hδ.update_zero hic v
    · rw [List.mem_cons, List.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exact hδ.update_zero hic v
      · show c.2.1 (update (update v i 0) i (v i)) = c.2.2
        rw [update_idem, update_eq_self]
        exact hv c hc
    · rw [List.mem_singleton] at hc'
      subst hc'
      rw [hδ.1.update_of_notMem hic]
      exact hv c' hc
  · have hx' : ∀ c ∈ l, c.2.1 (update x i (v i)) = c.2.2 ∧
        c.2.1 (update x i (x i + v i)) = c.2.2 := by
      intro c hc
      obtain ⟨hJ, hJI, hδ, hν⟩ := h1 c hc
      by_cases hic : i ∈ c.1
      · have h0 : c.2.1 x = 0 :=
          hx (c.1, c.2.1, 0) (List.mem_flatMap.2 ⟨c, hc, by simp [splitAtCoordinate, hic]⟩)
        have hvi : c.2.1 (update x i (v i)) = c.2.2 := by
          by_cases hJi : c.1 = {i}
          · rw [hδ.1 _ v fun j hj => by
              rw [hJi, mem_singleton] at hj
              subst hj
              simp]
            exact hv c hc
          · exact hx (c.1.erase i, fun x => c.2.1 (update x i (v i)), c.2.2)
              (List.mem_flatMap.2 ⟨c, hc, by simp [splitAtCoordinate, hic, hJi]⟩)
        refine ⟨hvi, ?_⟩
        rw [hδ.update_add hic, update_eq_self, h0, zero_add, hvi]
      · rw [hδ.1.update_of_notMem hic, hδ.1.update_of_notMem hic]
        have h := hx c (List.mem_flatMap.2 ⟨c, hc, by simp [splitAtCoordinate, hic]⟩)
        exact ⟨h, h⟩
    have e1 := h3 _ fun c hc => (hx' c hc).1
    have e2 := h3 _ fun c hc => (hx' c hc).2
    rw [hA.update_add hi, update_eq_self, e1, add_zero] at e2
    exact e2
  · rw [List.length_flatMap]
    calc (l.map fun c => (splitAtCoordinate i v c).length).sum ≤
          (l.map fun c => (splitAtCoordinate i v c).length).length • 2 :=
          List.sum_le_length_nsmul _ _ fun n hn => by
            obtain ⟨c, -, rfl⟩ := List.mem_map.1 hn
            exact length_splitAtCoordinate_le i v c
      _ = 2 * l.length := by rw [List.length_map, smul_eq_mul, mul_comm]

theorem exists_conditions_of_subset {I : Finset ι} {A : (ι → V) → H} (hA : IsMultilinear K I A)
    (l₀ : List (Finset ι × ((ι → V) → K) × K))
    (h1 : ∀ c ∈ l₀, c.1.Nonempty ∧ c.1 ⊆ I ∧ IsMultilinear K c.1 c.2.1)
    (h2 : ∃ v, ∀ c ∈ l₀, c.2.1 v = c.2.2) (h3 : ∀ x, (∀ c ∈ l₀, c.2.1 x = c.2.2) → A x = 0)
    (P : Finset ι) (hP : P ⊆ I) :
    ∃ l : List (Finset ι × ((ι → V) → K) × K),
      (∀ c ∈ l, c.1.Nonempty ∧ c.1 ⊆ I ∧ IsMultilinear K c.1 c.2.1 ∧
        ((c.1 ∩ P).Nonempty → c.2.2 = 0)) ∧
      (∃ v, ∀ c ∈ l, c.2.1 v = c.2.2) ∧ (∀ x, (∀ c ∈ l, c.2.1 x = c.2.2) → A x = 0) ∧
      l.length ≤ 2 ^ P.card * l₀.length := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨l₀, fun c hc => ⟨(h1 c hc).1, (h1 c hc).2.1, (h1 c hc).2.2, fun h => ?_⟩, h2, h3,
      by simp⟩
    simp at h
  | insert i P hiP ih =>
    obtain ⟨l, hl1, hl2, hl3, hl4⟩ := ih ((subset_insert i P).trans hP)
    obtain ⟨l', hl'1, hl'2, hl'3, hl'4⟩ :=
      exists_split_conditions hA (hP (mem_insert_self i P)) l hl1 hl2 hl3
    refine ⟨l', hl'1, hl'2, hl'3, ?_⟩
    rw [card_insert_of_notMem hiP, pow_succ]
    calc l'.length ≤ 2 * l.length := hl'4
      _ ≤ 2 * (2 ^ P.card * l₀.length) := Nat.mul_le_mul_left 2 hl4
      _ = 2 ^ P.card * 2 * l₀.length := by ring

theorem homogenisation {I : Finset ι} {A : (ι → V) → H} (hA : IsMultilinear K I A) {R : ℕ}
    (f : Fin R → (ι → V) → K) (ν : Fin R → K) (hf : ∀ j, IsMultiaffine K I (f j))
    (hD : ∃ v, ∀ j, f j v = ν j) (hDA : ∀ x, (∀ j, f j x = ν j) → A x = 0) :
    ∃ (R' : ℕ) (J : Fin R' → Finset ι) (δ : Fin R' → (ι → V) → K),
      R' ≤ 2 ^ (2 * I.card) * R ∧ (∀ i, (J i).Nonempty ∧ J i ⊆ I ∧ IsMultilinear K (J i) (δ i)) ∧
      ∀ x, (∀ i, δ i x = 0) → A x = 0 := by
  obtain ⟨v, hv⟩ := hD
  let l₀ : List (Finset ι × ((ι → V) → K) × K) := (List.finRange R).flatMap fun j =>
    (I.powerset.erase ∅).toList.map fun J => (J, part J (f j), part J (f j) v)
  have hmem : ∀ c ∈ l₀, ∃ j, ∃ J ∈ I.powerset.erase ∅, c = (J, part J (f j), part J (f j) v) :=
    fun c hc => by
      obtain ⟨j, -, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hc
      exact ⟨j, J, mem_toList.1 hJ, rfl⟩
  have hmem' : ∀ j, ∀ J ∈ I.powerset.erase ∅, (J, part J (f j), part J (f j) v) ∈ l₀ :=
    fun j J hJ => List.mem_flatMap.2 ⟨j, List.mem_finRange j,
      List.mem_map.2 ⟨J, mem_toList.2 hJ, rfl⟩⟩
  have h1 : ∀ c ∈ l₀, c.1.Nonempty ∧ c.1 ⊆ I ∧ IsMultilinear K c.1 c.2.1 := fun c hc => by
    obtain ⟨j, J, hJ, rfl⟩ := hmem c hc
    obtain ⟨hJ0, hJI⟩ := mem_erase.1 hJ
    exact ⟨nonempty_iff_ne_empty.2 hJ0, mem_powerset.1 hJI,
      isMultilinear_part (hf j) (mem_powerset.1 hJI)⟩
  have h2 : ∃ v', ∀ c ∈ l₀, c.2.1 v' = c.2.2 := ⟨v, fun c hc => by
    obtain ⟨j, J, -, rfl⟩ := hmem c hc
    rfl⟩
  have h3 : ∀ x, (∀ c ∈ l₀, c.2.1 x = c.2.2) → A x = 0 := fun x hx => hDA x fun j => by
    rw [← hv j, eq_sum_part (hf j).1 x, eq_sum_part (hf j).1 v]
    refine sum_congr rfl fun J hJ => ?_
    by_cases hJ0 : J = ∅
    · subst hJ0
      exact (dependsOn_part ∅ (f j)).const_of_empty x v
    · exact hx _ (hmem' j J (mem_erase.2 ⟨hJ0, hJ⟩))
  have hlen : l₀.length ≤ 2 ^ I.card * R := by
    rw [List.length_flatMap]
    calc (List.map (fun j => ((I.powerset.erase ∅).toList.map fun J =>
            (J, part J (f j), part J (f j) v)).length) (List.finRange R)).sum ≤
          (List.map (fun j => ((I.powerset.erase ∅).toList.map fun J =>
            (J, part J (f j), part J (f j) v)).length) (List.finRange R)).length • 2 ^ I.card :=
          List.sum_le_length_nsmul _ _ fun n hn => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
            rw [List.length_map, length_toList, ← card_powerset]
            exact card_erase_le
      _ = 2 ^ I.card * R := by rw [List.length_map, List.length_finRange, smul_eq_mul, mul_comm]
  obtain ⟨l, hl1, -, hl3, hl4⟩ := exists_conditions_of_subset hA l₀ h1 h2 h3 I subset_rfl
  refine ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2.1, ?_, fun i => ?_,
    fun x hx => hl3 x fun c hc => ?_⟩
  · calc l.length ≤ 2 ^ I.card * l₀.length := hl4
      _ ≤ 2 ^ I.card * (2 ^ I.card * R) := Nat.mul_le_mul_left _ hlen
      _ = 2 ^ (2 * I.card) * R := by rw [two_mul, pow_add, mul_assoc]
  · obtain ⟨h0, hI, hδ, -⟩ := hl1 _ (List.get_mem l i)
    exact ⟨h0, hI, hδ⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    obtain ⟨h0, hI, -, hν⟩ := hl1 _ hc
    rw [hν (by rwa [inter_eq_left.2 hI])]
    exact hx i

end B0105
