module

public import B0073.Graph.Basic
public import B0073.BravermanHe.Table

@[expose] public section

namespace B0073.BravermanHe

def point (i : ℕ) : ℕ × ℕ × ℕ :=
  points.getD i (0, 0, 0)

theorem mem_incidences {p : ℕ × ℕ} :
    p ∈ incidences ↔ p.1 < 91 ∧ 91 ≤ p.2 ∧ p.2 < 182 ∧ dot9 (point p.1) (point (p.2 - 91)) = 0 := by
  obtain ⟨a, b⟩ := p
  simp only [incidences, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    beq_iff_eq, Prod.mk.injEq, point]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hd⟩, rfl, rfl⟩
    refine ⟨hi, by omega, by omega, by simpa using hd⟩
  · rintro ⟨ha, hb1, hb2, hd⟩
    exact ⟨a, ha, b - 91, ⟨by omega, hd⟩, rfl, by omega⟩

theorem length_incidences : incidences.length = 910 := by
  decide +kernel

theorem nodup_incidences : incidences.Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun j j' h => by simpa using h
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
    intro x hxa hxb
    simp only [List.mem_map] at hxa hxb
    obtain ⟨j, -, rfl⟩ := hxa
    obtain ⟨j', -, h'⟩ := hxb
    exact hab (congrArg Prod.fst h').symm

theorem neighbors_spec : ∀ a < 91, ∀ j < 91,
    (dot9 (point a) (point j) == 0) = (pointNeighbors.getD a []).contains j := by
  decide +kernel

def fourCycleFree : Bool :=
  (List.range 91).all fun a => (List.range 91).all fun a' => a == a' ||
    (pointNeighbors.getD a []).all fun j => (pointNeighbors.getD a []).all fun j' =>
      j == j' ||
        !((pointNeighbors.getD a' []).contains j && (pointNeighbors.getD a' []).contains j')

theorem fourCycleFree_eq : fourCycleFree = true := by
  decide +kernel

theorem no_four_cycle : ∀ a < 91, ∀ a' < 91, a ≠ a' → ∀ j ∈ pointNeighbors.getD a [],
    ∀ j' ∈ pointNeighbors.getD a [], j ≠ j' → j ∈ pointNeighbors.getD a' [] →
      j' ∉ pointNeighbors.getD a' [] := by
  intro a ha a' ha' hne j hj j' hj' hjj hja hja'
  have h := fourCycleFree_eq
  simp only [fourCycleFree, List.all_eq_true, List.mem_range] at h
  have h1 := h a ha a' ha'
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, List.all_eq_true] at h1
  have h2 := h1 j hj j' hj'
  have c1 : (pointNeighbors.getD a' []).contains j = true := by simpa using hja
  have c2 : (pointNeighbors.getD a' []).contains j' = true := by simpa using hja'
  rw [c1, c2] at h2
  simp [hjj] at h2

theorem mem_neighbors {a b : ℕ} (h : (a, b) ∈ incidences) :
    a < 91 ∧ 91 ≤ b ∧ b < 182 ∧ b - 91 ∈ pointNeighbors.getD a [] := by
  obtain ⟨ha, hb1, hb2, hd⟩ := mem_incidences.1 h
  refine ⟨ha, hb1, hb2, ?_⟩
  have := neighbors_spec a ha (b - 91) (by omega)
  rw [hd, beq_self_eq_true, eq_comm] at this
  simpa using this

def arcIndex : network.E ⊕ network.S → Fin 910
  | .inl e => e.val
  | .inr s => s.val

theorem arcIndex_injective : Function.Injective arcIndex := by
  rintro (e | s) (e' | s') h <;> simp only [arcIndex] at h
  · exact congrArg _ (Subtype.ext h)
  · exact absurd (h ▸ s'.2.1) e.2
  · exact absurd (h ▸ s.2.1) e'.2
  · exact congrArg _ (Subtype.ext h)

def incidenceOf (a : network.E ⊕ network.S) : ℕ × ℕ :=
  incidences.getD (arcIndex a).val (0, 0)

theorem incidenceOf_mem (a : network.E ⊕ network.S) : incidenceOf a ∈ incidences := by
  have h : (arcIndex a).val < incidences.length := by
    rw [length_incidences]
    exact (arcIndex a).isLt
  rw [incidenceOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem incidenceOf_injective : Function.Injective incidenceOf := by
  intro a a' h
  have h1 : (arcIndex a).val < incidences.length := by
    rw [length_incidences]
    exact (arcIndex a).isLt
  have h2 : (arcIndex a').val < incidences.length := by
    rw [length_incidences]
    exact (arcIndex a').isLt
  rw [incidenceOf, incidenceOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    at h
  exact arcIndex_injective (Fin.ext ((List.Nodup.getElem_inj_iff nodup_incidences).1 h))

theorem vertex_val {x : ℕ} (h : x < 182) : (vertex x).val = x :=
  Nat.mod_eq_of_lt h

theorem joins_incidence {a : network.E ⊕ network.S} {x y : Fin 182}
    (h : Joins network.augmentedEnds a x y) :
    (x.val, y.val) = incidenceOf a ∨ (y.val, x.val) = incidenceOf a := by
  have hmem := mem_incidences.1 (incidenceOf_mem a)
  have hv1 := vertex_val (by omega : (incidenceOf a).1 < 182)
  have hv2 := vertex_val hmem.2.2.1
  have hcase : (network.augmentedEnds a : Fin 182 × Fin 182) =
      (vertex (incidenceOf a).1, vertex (incidenceOf a).2) ∨
      (network.augmentedEnds a : Fin 182 × Fin 182) =
        (vertex (incidenceOf a).2, vertex (incidenceOf a).1) := by
    have hends : network.augmentedEnds a = endpoints (arcIndex a).val := by
      cases a <;> rfl
    rw [hends]
    dsimp only [endpoints]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h' : (network.augmentedEnds a : Fin 182 × Fin 182) = (x, y) ∨
      (network.augmentedEnds a : Fin 182 × Fin 182) = (y, x) := h
  rcases hcase with hc | hc <;> rcases h' with h' | h' <;>
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.symm.trans h') <;> subst h1 h2 <;> simp [hv1, hv2]

theorem incidenceOf_eq_of_joins {a : network.E ⊕ network.S} {x y : Fin 182}
    (h : Joins network.augmentedEnds a x y) :
    incidenceOf a = if x.val < 91 then (x.val, y.val) else (y.val, x.val) := by
  have hm := mem_incidences.1 (incidenceOf_mem a)
  rcases joins_incidence h with h1 | h1 <;> rw [← h1] at hm ⊢ <;> split_ifs <;> simp_all
  omega

theorem adjacent_of_joins {a : network.E ⊕ network.S} {x y : Fin 182}
    (h : Joins network.augmentedEnds a x y) :
    (x.val < 91 ∧ (x.val, y.val) ∈ incidences ∧ 91 ≤ y.val) ∨
      (91 ≤ x.val ∧ (y.val, x.val) ∈ incidences ∧ y.val < 91) := by
  have hmem := incidenceOf_mem a
  have hb := mem_incidences.1 hmem
  rcases joins_incidence h with h1 | h1
  · rw [← h1] at hb hmem
    exact Or.inl ⟨hb.1, hmem, hb.2.1⟩
  · rw [← h1] at hb hmem
    exact Or.inr ⟨hb.2.1, hmem, hb.1⟩

theorem even_of_alternating {n : ℕ} (s : Fin (n + 1) → Bool) (h : ∀ i, s (i + 1) ≠ s i) :
    n % 2 = 1 := by
  have key : ∀ k (hk : k ≤ n), s ⟨k, by omega⟩ = (s 0 ^^ decide (k % 2 = 1)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hstep : (⟨k, by omega⟩ : Fin (n + 1)) + 1 = ⟨k + 1, by omega⟩ := by
        ext
        simp only [Fin.val_add, Fin.val_one']
        rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
      have := h ⟨k, by omega⟩
      rw [hstep, ih (by omega)] at this
      have hk2 : (k + 1) % 2 = 1 ↔ ¬ k % 2 = 1 := by omega
      revert this
      cases hs : s ⟨k + 1, by omega⟩ <;> cases s 0 <;> by_cases hk1 : k % 2 = 1 <;>
        simp [hk1, hk2]
  have hlast := h (Fin.last n)
  have hk : s (Fin.last n) = (s 0 ^^ decide (n % 2 = 1)) := key n le_rfl
  rw [Fin.last_add_one, hk] at hlast
  by_contra hn
  exact hlast (by simp [hn])

theorem cycle_length_ge_six : ∀ (n : ℕ) (c : Fin (n + 1) → network.E ⊕ network.S)
    (v : Fin (n + 1) → network.V), IsCycle network.augmentedEnds c v → 6 ≤ n + 1 := by
  intro n c v ⟨hc, hv, hj⟩
  have hside : ∀ i, decide ((v (i + 1)).val < 91) ≠ decide ((v i).val < 91) := by
    intro i
    rcases adjacent_of_joins (hj i) with h | h <;> simp only [ne_eq, decide_eq_decide] <;>
      omega
  have hodd := even_of_alternating (fun i => decide ((v i).val < 91)) hside
  by_contra hlt
  have hn : n = 1 ∨ n = 3 := by omega
  rcases hn with rfl | rfl
  · have e1 : (0 : Fin 2) + 1 = 1 := rfl
    have e2 : (1 : Fin 2) + 1 = 0 := rfl
    have j0 := hj 0
    have j1 := hj 1
    rw [e1] at j0
    rw [e2] at j1
    have h0 := incidenceOf_eq_of_joins j0
    have h1 := incidenceOf_eq_of_joins j1
    have hs := hside 0
    rw [e1] at hs
    have : incidenceOf (c 0) = incidenceOf (c 1) := by
      rw [h0, h1]
      by_cases hx : (v 0).val < 91 <;> by_cases hy : (v 1).val < 91 <;> simp_all
    exact absurd (hc (incidenceOf_injective this)) (by decide)
  · have e0 : (0 : Fin 4) + 1 = 1 := rfl
    have e1 : (1 : Fin 4) + 1 = 2 := rfl
    have e2 : (2 : Fin 4) + 1 = 3 := rfl
    have e3 : (3 : Fin 4) + 1 = 0 := rfl
    have j0 := adjacent_of_joins (hj 0)
    have j1 := adjacent_of_joins (hj 1)
    have j2 := adjacent_of_joins (hj 2)
    have j3 := adjacent_of_joins (hj 3)
    rw [e0] at j0
    rw [e1] at j1
    rw [e2] at j2
    rw [e3] at j3
    have h02 : (v 0).val ≠ (v 2).val := fun h => absurd (hv (Fin.ext h)) (by decide)
    have h13 : (v 1).val ≠ (v 3).val := fun h => absurd (hv (Fin.ext h)) (by decide)
    rcases j0 with ⟨p0, a01, l1⟩ | ⟨l0, a10, p1⟩
    · rcases j1 with ⟨p1, -, -⟩ | ⟨-, a21, p2⟩
      · omega
      rcases j2 with ⟨-, a23, l3⟩ | ⟨l2, -, -⟩
      · rcases j3 with ⟨p3, -, -⟩ | ⟨-, a03, -⟩
        · omega
        have n01 := mem_neighbors a01
        have n21 := mem_neighbors a21
        have n23 := mem_neighbors a23
        have n03 := mem_neighbors a03
        exact no_four_cycle _ n01.1 _ n21.1 h02 _ n01.2.2.2 _ n03.2.2.2 (by omega)
          n21.2.2.2 n23.2.2.2
      · omega
    · rcases j1 with ⟨-, a12, l2⟩ | ⟨l1, -, -⟩
      · rcases j2 with ⟨p2, -, -⟩ | ⟨-, a32, p3⟩
        · omega
        rcases j3 with ⟨-, a30, -⟩ | ⟨l3, -, -⟩
        · have n10 := mem_neighbors a10
          have n12 := mem_neighbors a12
          have n32 := mem_neighbors a32
          have n30 := mem_neighbors a30
          exact no_four_cycle _ n10.1 _ n30.1 h13 _ n10.2.2.2 _ n12.2.2.2 (by omega)
            n30.2.2.2 n32.2.2.2
        · omega
      · omega

theorem card_sessions : Fintype.card network.S = 157 := by
  decide +kernel

theorem card_edges : Fintype.card network.E = 735 := by
  decide +kernel

end B0073.BravermanHe
