module

public import B0192.LocallyIndicable.SubmonoidCharacter
public import Mathlib.Data.Finset.Max

public section

namespace B0192

variable {G : Type*} [Group G]

theorem exists_fg_subgroup_of_characters (T : Subgroup G) (ht : T.FG) (Y : Finset G) :
    ∃ (H : Subgroup G) (C : Submonoid G), T ≤ H ∧ H.FG ∧ H = invertibleElements C ∧
      (∀ y ∈ Y, y ∈ C ∨ y⁻¹ ∈ C) ∧ H = T ⊔ Subgroup.closure ((Y : Set G) ∩ H) ∧
      ∀ χ : H →* Multiplicative ℤ, (∀ x : H, x.val ∈ T → χ x = 1) → ∀ x, χ x = 1 := by
  classical
  let S (C : Submonoid G) := Y.filter (fun y => y ∈ invertibleElements C)
  let P (n : ℕ) := ∃ C : Submonoid G, T ≤ invertibleElements C ∧
    (∀ y ∈ Y, y ∈ C ∨ y⁻¹ ∈ C) ∧ (S C).card = n
  have hn : ∃ n, P n :=
    ⟨_, ⊤, fun _ _ => ⟨Submonoid.mem_top _, Submonoid.mem_top _⟩,
      fun _ _ => Or.inl (Submonoid.mem_top _), rfl⟩
  obtain ⟨C, hc, hy, hm⟩ := Nat.find_spec hn
  let H := T ⊔ Subgroup.closure (S C : Set G)
  have htH : T ≤ H := le_sup_left
  have hh : H ≤ invertibleElements C :=
    sup_le hc ((Subgroup.closure_le _).mpr fun _ h => (Finset.mem_filter.mp h).2)
  have he (y) (h : y ∈ Y) (hu : y ∈ invertibleElements C) : y ∈ H :=
    (show Subgroup.closure (S C : Set G) ≤ H from le_sup_right)
      (Subgroup.subset_closure (Finset.mem_filter.mpr ⟨h, hu⟩))
  have hs : (S C : Set G) = (Y : Set G) ∩ H := by
    ext y
    exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1,
      he y (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2⟩,
      fun h => Finset.mem_filter.mpr ⟨h.1, hh h.2⟩⟩
  let D (χ : H →* Multiplicative ℤ) := nonnegativeSubmonoid C χ
  have hd (χ : H →* Multiplicative ℤ) (y) (h : y ∈ Y) : y ∈ D χ ∨ y⁻¹ ∈ D χ :=
    mem_nonnegativeSubmonoid_or_inv C χ y (hy y h) (he y h)
  have hu (χ : H →* Multiplicative ℤ) (x : G) :
      x ∈ invertibleElements (D χ) ↔ ∃ h : x ∈ H, χ ⟨x, h⟩ = 1 :=
    mem_invertibleElements_nonnegativeSubmonoid C hh χ x
  have hfg : H.FG := ht.sup ((Subgroup.fg_iff _).mpr ⟨_, rfl, (S C).finite_toSet⟩)
  refine ⟨H, D 1, htH, hfg, ?_, hd 1, by rw [← hs], ?_⟩
  · ext x
    exact ⟨fun h => (hu 1 x).mpr ⟨h, rfl⟩, fun h => ((hu 1 x).mp h).1⟩
  intro χ hχ x
  have hle : T ≤ invertibleElements (D χ) := fun y h =>
    (hu χ y).mpr ⟨htH h, hχ ⟨y, htH h⟩ h⟩
  have hmin : (S C).card ≤ (S (D χ)).card :=
    hm.trans_le (Nat.find_min' hn ⟨D χ, hle, hd χ, rfl⟩)
  have hsub : S (D χ) ⊆ S C := by
    intro y h
    obtain ⟨hY, hi⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hY, hh ((hu χ y).mp hi).1⟩
  have heq : S (D χ) = S C := Finset.eq_of_subset_of_card_le hsub hmin
  have hall : H ≤ invertibleElements (D χ) := by
    apply sup_le hle
    rw [Subgroup.closure_le, ← heq]
    exact fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨_, h⟩ := (hu χ x.val).mp (hall x.2)
  exact h

end B0192
