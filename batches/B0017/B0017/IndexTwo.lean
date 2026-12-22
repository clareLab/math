module

public import B0017.SevenSubgroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {I G : Type} [AddCommGroup G] (bit : G →+ Fin 2) (H : I → AddSubgroup G)

open scoped Classical in
private theorem image_size (s : Finset I) :
    Nat.card ↥((s.inf H).map bit) = if ∃ x ∈ s.inf H, bit x = 1 then 2 else 1 := by
  classical
  split
  · next yes =>
    have full : (s.inf H).map bit = ⊤ := by
      apply top_unique
      intro i _
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
      · exact zero_mem _
      exact yes
    rw [full, AddSubgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_fin]
  · next no =>
    have small : (s.inf H).map bit = ⊥ := by
      apply bot_unique
      intro i hi
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
      · exact zero_mem _
      exact (no hi).elim
    rw [small]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

private theorem split_card (s : Finset I) :
    Nat.card ↥(s.inf H) = Nat.card ↥((s.inf H).map bit) * Nat.card ↥(s.inf (kernelPart bit H)) := by
  have eq : s.inf (kernelPart bit H) = (s.inf H).comap bit.ker.subtype := by
    ext x
    simp only [AddSubgroup.mem_comap, mem_meet, kernelPart]
  rw [eq, kernel_card bit]

theorem logIndex_eq_kernelPart_add [Finite G] (onto : Function.Surjective bit) :
    logIndex 2 H = logIndex 2 (kernelPart bit H) + kernelIndicator bit H := by
  classical
  have all : ∃ x ∈ (∅ : Finset I).inf H, bit x = 1 := by
    obtain ⟨x, hx⟩ := onto 1
    exact ⟨x, by simp, hx⟩
  have top := split_card bit H ∅
  rw [image_size, ite_eq_left all, inf_empty, inf_empty, AddSubgroup.card_top,
    AddSubgroup.card_top] at top
  funext s
  rw [logIndex, Pi.add_apply, logIndex, kernelIndicator, top, split_card bit H s, image_size,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hk : (Nat.card bit.ker : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := ↥bit.ker)).ne'
  have hs : (Nat.card ↥(s.inf (kernelPart bit H)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(s.inf (kernelPart bit H)))).ne'
  rw [Real.log_mul (by norm_num) hk]
  split <;> simp only [Nat.cast_ofNat, Nat.cast_one, one_mul,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hs]
    <;> field_simp <;> ring

end
end B0017.Z4Cube
