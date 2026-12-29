module

public import B0181.Flock.Coordinates
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Module

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ} {a b : α → ℤ} {B : Finset α}

theorem normalizedRow_ne_zero_iff {W : Submodule K (α → K)}
    (hB : Function.Bijective (restrictTo W ↑B)) {i j : α} (hi : i ∈ B) (hj : j ∉ B) :
    normalizedRow hB i j ≠ 0 ↔
      Function.Bijective (restrictTo W ↑(insert j (B.erase i))) := by
  let C := insert j (B.erase i)
  have hc : C.card = B.card := by
    rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have he : finrank K W = finrank K (↥(C : Set α) → K) := by
    rw [finrank_eq_ncard_of_bijective hB, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Set.ncard_coe_finset, hc]
  let w : W := ⟨_, normalizedRow_mem hB i⟩
  have hw (k : α) (hk : k ∈ B) : (w : α → K) k = if k = i then 1 else 0 :=
    normalizedRow_apply hB i hk
  constructor
  · intro hn
    suffices h : Function.Injective (restrictTo W ↑C) from
      ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp h⟩
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h₀ (k : α) (hk : k ∈ C) : (x : α → K) k = 0 := congrFun hx ⟨k, hk⟩
    have hex : x = (x : α → K) i • w := by
      apply hB.1
      funext k
      change (x : α → K) k = (x : α → K) i * (w : α → K) k
      rw [hw _ k.2]
      by_cases hki : k.val = i
      · simp [hki]
      · simp [hki, h₀ _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hki, k.2⟩))]
    have h₁ := h₀ j (Finset.mem_insert_self _ _)
    rw [hex] at h₁
    change (x : α → K) i * normalizedRow hB i j = 0 at h₁
    rw [hex, (mul_eq_zero.mp h₁).resolve_right hn, zero_smul]
  · intro hC hn
    have h : w = 0 := by
      apply hC.1
      funext k
      change (w : α → K) k = 0
      rcases Finset.mem_insert.mp k.property with h | h
      · rw [h]
        exact hn
      · obtain ⟨hne, hk⟩ := Finset.mem_erase.mp h
        rw [hw _ hk, ite_eq_right hne]
    have h₁ := hw i hi
    rw [h, ite_eq_left rfl] at h₁
    exact zero_ne_one h₁

theorem normalizedRow_eq_zero_of_not_isBase
    (hB : Function.Bijective (restrictTo (V a) ↑B)) {i j : α} (hi : i ∈ B) (hj : j ∉ B)
    (h : ¬ ∃ c, Function.Bijective (restrictTo (V c) ↑(insert j (B.erase i)))) :
    normalizedRow hB i j = 0 := by
  by_contra hn
  exact h ⟨a, (normalizedRow_ne_zero_iff hB hi hj).mp hn⟩

theorem normalizedRow_ne_zero_iff_eq (hV : IsFlock K r V)
    (hB : Function.Bijective (restrictTo (V a) ↑B)) {i j : α} (hi : i ∈ B) (hj : j ∉ B)
    (h : ∃ c, Function.Bijective (restrictTo (V c) ↑(insert j (B.erase i)))) :
    normalizedRow hB i j ≠ 0 ↔
      a j - a i = flockValuation V r (insert j (B.erase i)) - flockValuation V r B := by
  rw [normalizedRow_ne_zero_iff hB hi hj]
  have h₁ := flockValuation_eq hV hB
  have h₂ := sum_insert_erase (f := a) hi hj
  constructor
  · intro hc
    have h₃ := flockValuation_eq hV hc
    linarith
  · intro he
    obtain ⟨c, hc⟩ := h
    exact bijective_of_potential_le hV hc (by linarith)

end B0181
