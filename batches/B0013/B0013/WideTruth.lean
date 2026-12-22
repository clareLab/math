module

public import B0013.WideGame
import Mathlib.Tactic.Choose

@[expose] public section

namespace B0013.Wide
open Statements Finset

variable {h m n : Nat} {F : ThreeDNF h m n} {y : Fin n → Bool}

theorem certify (g : Fin m) (p : CellTuple h m) (u : UVar h m → Bool)
    (t : Fin h) (z : Cell h m) (j : Fin (h+1)) (hit : u (t, z) = true)
    (diff : z j ≠ p t j) :
    Check F y (location g p) u (selectCell t j z) := by
  refine ⟨selects_location g p, ⟨Or.inr ⟨t, by simp [useTable, selectCell]⟩, ?_⟩,
    fun _ => Or.inr (Or.inr rfl), fun _ _ => Or.inr (Or.inl rfl)⟩
  intro s
  by_cases same : s = t
  · subst s
    refine ⟨Or.inr ⟨j, by simp [axis, selectCell]⟩, ?_, ?_⟩
    · intro i
      refine ⟨Or.inr (by simp [digit, selectCell, Address.point]), ?_, ?_⟩
      · simpa only [digit, selectCell, Sum.elim_inr, ↓reduceIte] using (Address.chosen (z i)).2
      intro a
      by_cases ji : i = j
      · subst i
        by_cases eq : z j = a
        · subst a
          exact Or.inr (Or.inr (by simp [location, slot, Address.point, Ne.symm diff]))
        exact Or.inr (Or.inl (by simp [selectCell, digit, Address.point, eq]))
      exact Or.inl (by simp [axis, selectCell, ji])
    intro w
    by_cases same : z = w
    · exact Or.inl (same ▸ hit)
    have different : ∃ i, z i ≠ w i := by
      by_contra! no
      exact same (funext no)
    obtain ⟨i, ne⟩ := different
    exact Or.inr ⟨i, by simp [digit, selectCell, Address.point, ne]⟩
  refine ⟨Or.inl (by simp [useTable, selectCell, same]), ?_, ?_⟩
  · simp [useTable, selectCell, same, digit, axis, Address.chain]
  exact fun _ => Or.inr ⟨0, by simp [digit, selectCell, same]⟩

theorem win (good : DNF F y) : ∃ x, ∀ u, ∃ v, Check F y x u v := by
  obtain ⟨⟨g, p⟩, hz⟩ := good
  refine ⟨location g p, fun u => ?_⟩
  by_cases other : ∃ t z j, u (t, z) = true ∧ z j ≠ p t j
  · obtain ⟨t, z, j, hit, ne⟩ := other
    exact ⟨_, certify g p u t z j hit ne⟩
  refine ⟨normal g, selects_location g p, ?_, ?_, ?_⟩
  · refine ⟨Or.inl rfl, fun _ => ⟨Or.inl rfl, ?_, ?_⟩⟩
    · simp [useTable, normal, digit, axis, Address.chain]
    exact fun _ => Or.inr ⟨0, rfl⟩
  · intro i
    by_cases e : i = g <;> simp [location, Address.point, group, disable, normal, e, Ne.symm]
  rintro ⟨i, q⟩ l
  by_cases e : i = g
  · subst i
    by_cases empty : ∃ t, u (t, q t) = false
    · exact Or.inr (Or.inr empty)
    have eq : q = p := by
      funext t j
      by_contra diff
      have hit : u (t, q t) = true := by
        cases hh : u (t, q t)
        · exact (empty ⟨_, hh⟩).elim
        rfl
      exact other ⟨t, q t, j, hit, diff⟩
    subst q
    exact Or.inl (hz l)
  exact Or.inr (Or.inl (by simp [disable, normal, e]))

theorem sound (ok : ∃ x, ∀ u, ∃ v, Check F y x u v) : DNF F y := by
  obtain ⟨x, all⟩ := ok
  obtain ⟨_, sel, _, _, _⟩ := all (fun _ => false)
  obtain ⟨g, hg⟩ := Address.has_point (sel (group h))
  choose p hp using (fun t j => Address.has_point (sel (slot t j)))
  let u : UVar h m → Bool := fun (t, z) => decide (z = p t)
  obtain ⟨v, _, ⟨active, guard⟩, close, data⟩ := all u
  have off : v (extra h m) ≠ true := by
    intro on
    obtain ⟨t, yes⟩ := active.resolve_left (by simp [on])
    obtain ⟨axisChosen, provide, read⟩ := guard t
    obtain ⟨j, hj⟩ := axisChosen.resolve_left (by simp [yes])
    have each (i) : ∃ a : Fin m, v (digit t i (.inl a)) = true :=
      Address.has_point (z := fun b => v (digit t i b))
        ⟨(provide i).1.resolve_left (by simp [yes]), (provide i).2.1⟩
    choose z hz using each
    have hit := (read z).resolve_right (by simp [hz])
    have eq : z = p t := of_decide_eq_true hit
    have no := (((provide j).2.2 (z j)).resolve_left (by simp [hj])).resolve_left
      (by simp [hz])
    rw [eq, hp t j] at no
    contradiction
  have enabled := ((close g).resolve_left (by simp [hg])).resolve_right off
  refine ⟨(g, p), fun l => (data _ l).resolve_right ?_⟩
  simp [enabled, u]

theorem game (F : ThreeDNF h m n) (y : Fin n → Bool) :
    (∃ x, ∀ u, ∃ v, Check F y x u v) ↔ DNF F y := ⟨sound, win⟩

end B0013.Wide
