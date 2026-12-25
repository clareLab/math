module

public import B0079.Biaffine.Network
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace B0079

noncomputable section

variable (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℕ) (lab : Fin (s * s) ≃ K)

abbrev CellParam := {x : Fin (s * s) × Fin (s * s) × K // ¬ IsDemandCell s x.1 x.2.1}

abbrev PathParam := Bool × Fin (s * s - 2 * blockSize s) × K × Fin (2 * blockSize s) × Fin 3

def middleIndex (hs : 2 ≤ s) (m : Fin (s * s - 2 * blockSize s)) : Fin (s * s) :=
  ⟨blockSize s + m, by have := m.2; have := blockSize_lt s hs; omega⟩

def outerIndex (hs : 2 ≤ s) (k : Fin (2 * blockSize s)) : Fin (s * s) :=
  if h : k.val < blockSize s then ⟨k, by have := blockSize_lt s hs; omega⟩
  else ⟨s * s - 2 * blockSize s + k, by have := k.2; have := blockSize_lt s hs; omega⟩

def paramEdge (hs : 2 ≤ s) : CellParam K s ⊕ PathParam K s → Sym2 (BiaffineVertex (s * s) K)
  | .inl x => s(.base false x.1.1 x.1.2.2,
      .base true x.1.2.1 (incidenceSum K s lab false x.1.1 x.1.2.1 - x.1.2.2))
  | .inr (a, m, c, k, h) =>
      if h.val = 0 then s(.base a (middleIndex s hs m) c,
        .path a (middleIndex s hs m) c (outerIndex s hs k) false)
      else if h.val = 1 then s(.path a (middleIndex s hs m) c (outerIndex s hs k) false,
        .path a (middleIndex s hs m) c (outerIndex s hs k) true)
      else s(.path a (middleIndex s hs m) c (outerIndex s hs k) true, .hub)

omit [Field K] [Fintype K] [DecidableEq K] in
theorem outerIndex_of_lt (hs : 2 ≤ s) (k : Fin (2 * blockSize s)) (h : k.val < blockSize s) :
    (outerIndex s hs k).val = k.val := by
  unfold outerIndex
  split_ifs
  rfl

omit [Field K] [Fintype K] [DecidableEq K] in
theorem outerIndex_of_ge (hs : 2 ≤ s) (k : Fin (2 * blockSize s)) (h : blockSize s ≤ k.val) :
    (outerIndex s hs k).val = s * s - 2 * blockSize s + k.val := by
  unfold outerIndex
  split_ifs with h'
  · omega
  · rfl

omit [Field K] [Fintype K] [DecidableEq K] in
theorem exists_path_index (hs : 2 ≤ s) {i j : Fin (s * s)} (h : IsPathPair s i j) :
    ∃ m k, middleIndex s hs m = i ∧ outerIndex s hs k = j := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := blockSize_lt s hs
  refine ⟨⟨i - blockSize s, by omega⟩, ?_⟩
  rcases h3 with h3 | h3
  · refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · ext; simp [middleIndex]; omega
    · ext; rw [outerIndex_of_lt s hs _ h3]
  · have hj := j.2
    refine ⟨⟨j + 2 * blockSize s - s * s, by omega⟩, ?_, ?_⟩
    · ext; simp [middleIndex]; omega
    · ext
      rw [outerIndex_of_ge s hs _ (by simp only; omega)]
      simp only
      omega

omit [Fintype K] [DecidableEq K] in
theorem rel_mem_range (hs : 2 ≤ s) {u v : BiaffineVertex (s * s) K}
    (h : biaffineRel K s lab u v) : s(u, v) ∈ Set.range (paramEdge K s lab hs) := by
  cases u with
  | base a i c =>
    cases v with
    | base a' j c' =>
      obtain ⟨rfl, h1, h2⟩ := h
      cases a with
      | false =>
        refine ⟨.inl ⟨(i, j, c), h2⟩, ?_⟩
        simp only [paramEdge, Bool.not_false]
        rw [← h1]
        simp
      | true =>
        refine ⟨.inl ⟨(j, i, c'), fun h' => h2 ((isDemandCell_comm s i j).mpr h')⟩, ?_⟩
        simp only [paramEdge]
        rw [show incidenceSum K s lab false j i = incidenceSum K s lab true i j from
          incidenceSum_comm K s lab true i j, ← h1]
        simp [Sym2.eq_swap]
    | hub => exact h.elim
    | path a' i' c' j p =>
      obtain ⟨rfl, rfl, rfl, rfl, h5⟩ := h
      obtain ⟨m, k, hm, hk⟩ := exists_path_index s hs h5
      exact ⟨.inr (a', m, c', k, 0), by simp [paramEdge, hm, hk]⟩
  | hub => cases v <;> exact h.elim
  | path a i c j p =>
    cases v with
    | base _ _ _ => exact h.elim
    | hub =>
      obtain ⟨rfl, h5⟩ := h
      obtain ⟨m, k, hm, hk⟩ := exists_path_index s hs h5
      exact ⟨.inr (a, m, c, k, 2), by simp [paramEdge, hm, hk]⟩
    | path a' i' c' j' p' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h5⟩ := h
      obtain ⟨m, k, hm, hk⟩ := exists_path_index s hs h5
      exact ⟨.inr (a', m, c', k, 1), by simp [paramEdge, hm, hk]⟩

theorem edgeSet_subset_range (hs : 2 ≤ s) :
    (biaffineNetwork K s lab hs).graph.edgeSet ⊆ Set.range (paramEdge K s lab hs) := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (SimpleGraph.fromRel (biaffineRel K s lab)).Adj u v := he
    rcases hadj.2 with h | h
    · exact rel_mem_range K s lab hs h
    · rw [Sym2.eq_swap]
      exact rel_mem_range K s lab hs h

theorem card_edgeSet_le (hs : 2 ≤ s) :
    Nat.card (biaffineNetwork K s lab hs).graph.edgeSet ≤
      Fintype.card (CellParam K s) + Fintype.card (PathParam K s) := by
  calc Nat.card (biaffineNetwork K s lab hs).graph.edgeSet
      ≤ Nat.card (Set.range (paramEdge K s lab hs)) :=
        Nat.card_mono (Set.toFinite _) (edgeSet_subset_range K s lab hs)
    _ ≤ Nat.card (CellParam K s ⊕ PathParam K s) :=
        Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = Fintype.card (CellParam K s) + Fintype.card (PathParam K s) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sum]

def sessionCell (hs : 2 ≤ s) (σ : Session K s) :
    {x : Fin (s * s) × Fin (s * s) × K // IsDemandCell s x.1 x.2.1} :=
  if σ.1 = false then
    ⟨(lowIndex s hs σ.2.1.1, highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega), σ.2.2),
      isDemandCell_session K s hs σ⟩
  else
    ⟨(highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega), lowIndex s hs σ.2.1.1,
      incidenceSum K s lab true (lowIndex s hs σ.2.1.1)
        (highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega)) - σ.2.2),
      (isDemandCell_comm s _ _).mp (isDemandCell_session K s hs σ)⟩

omit [Fintype K] in
theorem sessionCell_injective (hs : 2 ≤ s) : Function.Injective (sessionCell K s lab hs) := by
  have hA := blockSize_lt s hs
  rintro ⟨a, ⟨i, l⟩, c⟩ ⟨a', ⟨i', l'⟩, c'⟩ h
  have hl := l.2
  have hl' := l'.2
  have hi1 := i.2
  have hi2 := i'.2
  have h1 := congrArg (fun x => x.1.1.val) h
  have h2 := congrArg (fun x => x.1.2.1.val) h
  have h3 := congrArg (fun x => x.1.2.2) h
  cases a <;> cases a' <;> simp [sessionCell, lowIndex, highIndex] at h1 h2 h3
  · have hi : i = i' := Fin.ext h1
    subst hi
    have hl2 : l = l' := Fin.ext (by omega)
    subst hl2 h3
    rfl
  · omega
  · omega
  · have hi : i = i' := Fin.ext h2
    subst hi
    have hl2 : l = l' := Fin.ext (by omega)
    subst hl2
    rw [sub_right_inj.mp h3]

omit [Field K] [DecidableEq K] in
theorem card_session (hcard : Fintype.card K = s * s) :
    Fintype.card (Session K s) = blockSize s * (blockSize s - 1) * (s * s) := by
  have hsum : (∑ a : Fin (blockSize s), (blockSize s - 1 - a)) * 2 =
      blockSize s * (blockSize s - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => blockSize s - 1 - a),
      Finset.sum_range_reflect (fun a => a) (blockSize s), Finset.sum_range_id_mul_two]
  simp only [Session, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin,
    hcard]
  rw [← hsum]
  ring

theorem card_edgeSet_lt (hs : 128 ≤ s) (hs2 : 2 ≤ s) (hcard : Fintype.card K = s * s) :
    Nat.card (biaffineNetwork K s lab hs2).graph.edgeSet <
      4 * Fintype.card (biaffineNetwork K s lab hs2).S := by
  have hE := card_edgeSet_le K s lab hs2
  have hS : Fintype.card (biaffineNetwork K s lab hs2).S =
      blockSize s * (blockSize s - 1) * (s * s) := card_session K s hcard
  have hdel : blockSize s * (blockSize s - 1) * (s * s) ≤
      Fintype.card {x : Fin (s * s) × Fin (s * s) × K // IsDemandCell s x.1 x.2.1} := by
    rw [← card_session K s hcard]
    exact Fintype.card_le_of_injective _ (sessionCell_injective K s lab hs2)
  have hcell : Fintype.card (CellParam K s) = s * s * (s * s) * (s * s) -
      Fintype.card {x : Fin (s * s) × Fin (s * s) × K // IsDemandCell s x.1 x.2.1} := by
    rw [Fintype.card_subtype_compl]
    congr 1
    simp only [Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hpath : Fintype.card (PathParam K s) =
      12 * (s * s) * blockSize s * (s * s - 2 * blockSize s) := by
    simp only [PathParam, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hcard]
    ring
  have hkey := Nat.mul_lt_mul_of_pos_left (blockSize_card_lt s hs) (by positivity : 0 < s * s)
  have e1 : s * s * (s * s * (s * s) + 12 * blockSize s * (s * s - 2 * blockSize s)) =
      s * s * (s * s) * (s * s) + 12 * (s * s) * blockSize s * (s * s - 2 * blockSize s) := by
    ring
  have e2 : s * s * (5 * (blockSize s * (blockSize s - 1))) =
      5 * (blockSize s * (blockSize s - 1) * (s * s)) := by ring
  rw [e1, e2] at hkey
  rw [hS]
  calc Nat.card (biaffineNetwork K s lab hs2).graph.edgeSet
      ≤ Fintype.card (CellParam K s) + Fintype.card (PathParam K s) := hE
    _ = (s * s * (s * s) * (s * s) -
          Fintype.card {x : Fin (s * s) × Fin (s * s) × K // IsDemandCell s x.1 x.2.1}) +
        12 * (s * s) * blockSize s * (s * s - 2 * blockSize s) := by rw [hcell, hpath]
    _ ≤ (s * s * (s * s) * (s * s) - blockSize s * (blockSize s - 1) * (s * s)) +
        12 * (s * s) * blockSize s * (s * s - 2 * blockSize s) := by omega
    _ < 4 * (blockSize s * (blockSize s - 1) * (s * s)) := by
        have hHX : blockSize s * (blockSize s - 1) * (s * s) ≤ s * s * (s * s) * (s * s) := by
          have := blockSize_lt s hs2
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul <;> omega
        generalize s * s * (s * s) * (s * s) = X at hkey hHX ⊢
        generalize 12 * (s * s) * blockSize s * (s * s - 2 * blockSize s) = Y at hkey hHX ⊢
        generalize blockSize s * (blockSize s - 1) * (s * s) = H at hkey hHX ⊢
        omega

end

end B0079
