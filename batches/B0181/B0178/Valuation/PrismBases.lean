module

public import B0178.Valuation.PrismTree
public import B0178.Valuation.Translation

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ}

structure HasPrismBases (S : Set (Finset (PrismPoint N l))) : Prop where
  subset : ∀ s ∈ S, (prismMatroid N l).IsBase ↑s
  frame : {P, B, A} ∈ S
  unit : {X1, B, A} ∈ S
  unit_left : {P, B, X1} ∈ S
  origin_left : {P, B, Z0} ∈ S
  origin_right : {P, A, Z0} ∈ S
  vertex : ∀ c i, {P, B, xVertex c i} ∈ S
  edge_right : ∀ c i, {P, A, edge c i} ∈ S
  edge_left : ∀ c i, i.val % 2 = 1 → {P, B, edge c i} ∈ S

variable {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {ν : Finset (PrismPoint N l) → R}

omit [IsOrderedAddMonoid R] in
theorem prism_exchange_bounds (hν : IsMatroidValuation (prismMatroid N l) ν)
    {x : PrismPoint N l} (hx : HasPrismBound ν x)
    (ht : OnPencil .X x ∨ OnPencil .Y x ∨ OnPencil .Z x) :
    (∀ i ∈ ({P, B, A} : Finset (PrismPoint N l)),
      (prismMatroid N l).IsBase ↑(insert x (({P, B, A} : Finset _).erase i)) →
      prismBound ν x ≤ ν (insert x (({P, B, A} : Finset _).erase i)) +
        (if i = A then prismDifference ν X1 else if i = B then prismOffset ν else 0)) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [erase_triple_left (by simp) (by simp)]
    simpa using (show (prismMatroid N l).IsBase ↑({x, B, A} : Finset _) →
      prismBound ν x ≤ ν {x, B, A} from hx)
  · rw [erase_triple_mid (by simp) (by simp), triple_swap₁₂ x P A, triple_swap₂₃ P x A]
    simp only [reduceCtorEq, ↓reduceIte]
    intro hb
    rcases ht with h | h | h
    · exact (prismMatroid_not_isBase (a := P) (b := A) .X trivial trivial h.1 hb).elim
    · exact (prismBound_Y h).le
    · exact (prismBound_Z_eq hν h).le
  · rw [erase_triple_right (by simp) (by simp), triple_swap₁₂ x P B, triple_swap₂₃ P x B]
    simp only [↓reduceIte]
    intro hb
    rcases ht with h | h | h
    · exact (prismBound_X h).le
    · exact (prismMatroid_not_isBase (a := P) (b := B) .Y trivial trivial h.1 hb).elim
    · exact (prismBound_Z h).le

theorem exists_hasPrismBases (hν : IsMatroidValuation (prismMatroid N l) ν) (hl : 2 ≤ l) :
    ∃ a : PrismPoint N l → R, HasPrismBases (initialBases (prismMatroid N l) ν a) := by
  have ha : OnPencil .X (A : PrismPoint N l) := ⟨trivial, by simp⟩
  have hb : OnPencil .Y (B : PrismPoint N l) := ⟨trivial, by simp⟩
  have hz : OnPencil .Z (Z0 : PrismPoint N l) := ⟨trivial, by simp⟩
  have hu : OnPencil .X (X1 : PrismPoint N l) := ⟨trivial, by simp⟩
  let d : PrismPoint N l → R :=
    fun i => if i = A then prismDifference ν X1 else if i = B then prismOffset ν else 0
  obtain ⟨a, hbase, h⟩ := exists_initialBases_of_bounds hν
    (hb.isBase ha trivial trivial (by simp)) d (prismBound ν)
  let S := initialBases (prismMatroid N l) ν a
  have hleft {x : PrismPoint N l} (hx : HasPrismBound ν x)
      (ht : OnPencil .X x ∨ OnPencil .Z x) : ({P, B, x} : Finset _) ∈ S := by
    by_cases hj : x ∈ ({P, B, A} : Finset _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact (ht.elim (fun h => h.2 rfl) (fun h => h.2 rfl)).elim
      · exact (ht.elim (fun h => h.ne hb trivial trivial (by simp) rfl)
          (fun h => h.ne hb trivial trivial (by simp) rfl)).elim
      · exact hbase
    have H := h x hj (prism_exchange_bounds hν hx (ht.imp_right Or.inr)) A (by simp)
    rw [erase_triple_right (by simp) (by simp), triple_swap₁₂ x P B, triple_swap₂₃ P x B] at H
    rcases ht with ht | ht
    · exact H (hb.isBase ht trivial trivial (by simp)) (by simp [d, prismBound_X ht])
    · exact H (hb.isBase ht trivial trivial (by simp)) (by simp [d, prismBound_Z ht])
  have hright {x : PrismPoint N l} (hx : HasPrismBound ν x)
      (ht : OnPencil .Y x ∨ OnPencil .Z x) (hj : x ∉ ({P, B, A} : Finset _)) :
      ({P, A, x} : Finset _) ∈ S := by
    have H := h x hj (prism_exchange_bounds hν hx (Or.inr ht)) B (by simp)
    rw [erase_triple_mid (by simp) (by simp), triple_swap₁₂ x P A, triple_swap₂₃ P x A] at H
    rcases ht with ht | ht
    · exact H (ha.isBase ht trivial trivial (by simp)) (by simp [d, prismBound_Y ht])
    · exact H (ha.isBase ht trivial trivial (by simp)) (by simp [d, prismBound_Z_eq hν ht])
  have hz' : HasPrismBound ν Z0 := fun h =>
    (prismMatroid_not_isBase (a := Z0) (b := B) (c := A) .AB trivial trivial trivial h).elim
  have heq := prismBound_eq_of_weight_eq_zero (ν := ν) hu (by simp [prismWeight])
  have hu' : HasPrismBound ν X1 := fun _ => heq.le
  obtain ⟨hedge, hrung⟩ := prismBound_edges_rungs hν hl
  refine ⟨a, fun _ hs => hs.1, hbase, ?_, hleft hu' (Or.inl hu), hleft hz' (Or.inr hz),
    hright hz' (Or.inr hz) (by simp), ?_, ?_, ?_⟩
  · have H := h X1 (by simp) (prism_exchange_bounds hν hu' (Or.inl hu)) P (by simp)
    rw [erase_triple_left (by simp) (by simp)] at H
    exact H (prismMatroid_isBase_of_mem (c := B) .X hu.1 ha.1 (by simp) (by simp [PrismLine.Mem])
      |> fun hh => by rwa [triple_swap₁₂] at hh) (by simp [d, heq])
  · intro c i
    unfold xVertex
    split_ifs
    · exact hleft hu' (Or.inl hu)
    · exact hbase
    · exact hleft (hrung _) (Or.inl ⟨trivial, by simp⟩)
  · intro c i
    apply hright (hedge c i) _ (by simp)
    by_cases hi : i.val % 2 = 0
    · exact Or.inl (onPencil_edge_Y c i hi)
    · exact Or.inr (onPencil_edge_Z c i (by omega))
  · exact fun c i hi => hleft (hedge c i) (Or.inr (onPencil_edge_Z c i hi))

end B0178
