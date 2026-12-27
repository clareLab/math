module

public import B0061.Bernoulli.Basic

@[expose] public section

namespace B0061

open Finset

variable {α : Type*} [DecidableEq α]

theorem bern_union (p q : ℝ) (Ω : Finset α) (φ : Finset α → ℝ) :
    bern p Ω (fun S => bern q Ω (fun U => φ (S ∪ U))) = bern (p + q - p * q) Ω φ := by
  induction Ω using Finset.induction_on generalizing φ with
  | empty => simp only [bern_empty, Finset.union_empty]
  | insert x Ω hx ih =>
    simp only [bern_insert hx, Finset.insert_union, Finset.union_insert, Finset.insert_idem,
      bern_add, bern_const_mul]
    rw [ih (fun V => φ (insert x V)), ih φ]
    ring

private theorem insert_sdiff_insert_of_notMem {x : α} {Ω : Finset α} (hx : x ∉ Ω)
    (M : Finset α) : insert x Ω \ insert x M = Ω \ M := by
  ext a
  by_cases ha : a = x
  · subst ha
    simp [hx]
  · simp [ha]

theorem bern_mix_sdiff (δ s : ℝ) (Ω : Finset α) (φ : Finset α → ℝ) :
    bern δ Ω (fun M => bern s (Ω \ M) φ) = bern ((1 - δ) * s) Ω φ := by
  induction Ω using Finset.induction_on generalizing φ with
  | empty => simp only [bern_empty, Finset.empty_sdiff]
  | insert x Ω hx ih =>
    have h1 : bern δ Ω (fun M => bern s (insert x Ω \ insert x M) φ) =
        bern δ Ω (fun M => bern s (Ω \ M) φ) :=
      bern_congr fun M _ => by rw [insert_sdiff_insert_of_notMem hx M]
    have h2 : bern δ Ω (fun M => bern s (insert x Ω \ M) φ) =
        s * bern δ Ω (fun M => bern s (Ω \ M) (fun S => φ (insert x S))) +
          (1 - s) * bern δ Ω (fun M => bern s (Ω \ M) φ) := by
      rw [← bern_const_mul, ← bern_const_mul, ← bern_add]
      refine bern_congr fun M hM => ?_
      have hxM : x ∉ M := fun h => hx (hM h)
      have hxs : x ∉ Ω \ M := fun h => hx (Finset.mem_sdiff.mp h).1
      rw [Finset.insert_sdiff_of_notMem Ω hxM, bern_insert hxs]
    rw [bern_insert hx, h1, h2, ih, ih, bern_insert hx]
    ring

theorem bern_mix_union (δ s : ℝ) (Ω : Finset α) (φ : Finset α → ℝ) :
    bern δ Ω (fun M => bern s (Ω \ M) (fun S => φ (S ∪ M))) = bern ((1 - δ) * s + δ) Ω φ := by
  induction Ω using Finset.induction_on generalizing φ with
  | empty => simp only [bern_empty, Finset.empty_sdiff, Finset.empty_union]
  | insert x Ω hx ih =>
    have h1 : bern δ Ω (fun M => bern s (insert x Ω \ insert x M)
          (fun S => φ (S ∪ insert x M))) =
        bern δ Ω (fun M => bern s (Ω \ M) (fun S => φ (insert x (S ∪ M)))) :=
      bern_congr fun M _ => by
        rw [insert_sdiff_insert_of_notMem hx M]
        simp only [Finset.union_insert]
    have h2 : bern δ Ω (fun M => bern s (insert x Ω \ M) (fun S => φ (S ∪ M))) =
        s * bern δ Ω (fun M => bern s (Ω \ M) (fun S => φ (insert x (S ∪ M)))) +
          (1 - s) * bern δ Ω (fun M => bern s (Ω \ M) (fun S => φ (S ∪ M))) := by
      rw [← bern_const_mul, ← bern_const_mul, ← bern_add]
      refine bern_congr fun M hM => ?_
      have hxM : x ∉ M := fun h => hx (hM h)
      have hxs : x ∉ Ω \ M := fun h => hx (Finset.mem_sdiff.mp h).1
      rw [Finset.insert_sdiff_of_notMem Ω hxM, bern_insert hxs]
      simp only [Finset.insert_union]
    rw [bern_insert hx, h1, h2, ih (fun V => φ (insert x V)), ih φ, bern_insert hx]
    ring

theorem bern_monotoneOn {Ω : Finset α} {φ : Finset α → ℝ}
    (hφ : ∀ S T, S ⊆ T → T ⊆ Ω → φ S ≤ φ T) :
    MonotoneOn (fun p => bern p Ω φ) (Set.Icc 0 1) := by
  intro p hp p' hp' hpp'
  show bern p Ω φ ≤ bern p' Ω φ
  rcases eq_or_lt_of_le hp.2 with h1 | h1
  · have hp'1 : p' = 1 := le_antisymm hp'.2 (by linarith)
    exact le_of_eq (by rw [h1, hp'1])
  · have h1p : 0 < 1 - p := sub_pos.mpr h1
    have hr0 : 0 ≤ (p' - p) / (1 - p) := div_nonneg (sub_nonneg.mpr hpp') h1p.le
    have hr1 : (p' - p) / (1 - p) ≤ 1 := (div_le_one₀ h1p).mpr (by linarith [hp'.2])
    have hpr : p + (p' - p) / (1 - p) - p * ((p' - p) / (1 - p)) = p' := by
      have h2 : (p' - p) / (1 - p) * (1 - p) = p' - p := div_mul_cancel₀ (p' - p) h1p.ne'
      linear_combination h2
    calc bern p Ω φ = bern p Ω (fun S => bern ((p' - p) / (1 - p)) Ω (fun _ => φ S)) := by
          simp only [bern_const]
      _ ≤ bern p Ω (fun S => bern ((p' - p) / (1 - p)) Ω (fun U => φ (S ∪ U))) :=
          bern_mono hp.1 hp.2 fun S hS => bern_mono hr0 hr1 fun U hU =>
            hφ S (S ∪ U) Finset.subset_union_left (Finset.union_subset hS hU)
      _ = bern p' Ω φ := by rw [bern_union, hpr]

theorem bern_antitoneOn {Ω : Finset α} {φ : Finset α → ℝ}
    (hφ : ∀ S T, S ⊆ T → T ⊆ Ω → φ T ≤ φ S) :
    AntitoneOn (fun p => bern p Ω φ) (Set.Icc 0 1) := by
  have h := bern_monotoneOn (Ω := Ω) (φ := fun S => -φ S) fun S T hST hT =>
    neg_le_neg (hφ S T hST hT)
  intro p hp p' hp' hpp'
  have h' : bern p Ω (fun S => -φ S) ≤ bern p' Ω (fun S => -φ S) := h hp hp' hpp'
  rw [bern_neg, bern_neg] at h'
  exact neg_le_neg_iff.mp h'

end B0061
