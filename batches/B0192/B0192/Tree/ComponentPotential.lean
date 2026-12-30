module

public import B0192.Tree.ComponentGraph

public section

namespace B0192

open SimpleGraph

universe u

variable {V : Type u} {Γ : SimpleGraph V} (Y : ℤ → SimpleGraph V)

theorem exists_component_potential (hΓ : Γ.IsTree) (hy : ∀ i, Y i ≤ Γ)
    (hi : HasIntervalSupport Y) (j : ℤ) (c : V → ℤ)
    (hc : ∀ x y, (Y j).Adj x y → (Y (j + 1)).Adj x y → c x = c y) :
    ∃ p : LevelComponent Y → ℤ, ∀ i x,
      p (levelComponent Y (i + 1) x) - p (levelComponent Y i x) =
        if i = j then c x else 0 := by
  classical
  let L (x y : V) := ∃ i ≤ j, (Y i).Adj x y
  let E (x y : V) : ℤ := if L x y then 0 else c x - c y
  have ha (x y : V) (_ : Γ.Adj x y) : E y x = -E x y := by
    have hh : L y x ↔ L x y := by
      constructor <;> rintro ⟨i, h, h'⟩ <;> exact ⟨i, h, h'.symm⟩
    simp only [E, hh]
    split <;> omega
  obtain ⟨p, hp⟩ := exists_potential_of_isTree hΓ E ha
  let f (i : ℤ) (x : V) := p x + if i ≤ j then 0 else c x
  have hf (i : ℤ) (x y : V) (h : (Y i).Adj x y) : f i x = f i y := by
    have he := hp x y (hy i h)
    unfold f
    by_cases hij : i ≤ j
    · have hL : L x y := ⟨i, hij, h⟩
      simp only [E, ite_eq_left hL, ite_eq_left hij] at he ⊢
      omega
    rw [ite_eq_right hij, ite_eq_right hij]
    by_cases hL : L x y
    · rw [show E x y = 0 from ite_eq_left hL] at he
      obtain ⟨k, hk, hky⟩ := hL
      have hh := hc x y (hi x y k j i hk (by omega) hky h)
        (hi x y k (j + 1) i (by omega) (by omega) hky h)
      omega
    rw [show E x y = c x - c y from ite_eq_right hL] at he
    omega
  have hw (i : ℤ) (x y : V) (w : (Y i).Walk x y) : f i x = f i y := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hf i _ _ h).trans ih
  refine ⟨fun z => ConnectedComponent.lift (f z.1) (fun x y w _ => hw _ x y w) z.2, ?_⟩
  intro i x
  change f (i + 1) x - f i x = _
  unfold f
  split_ifs <;> omega

end B0192
