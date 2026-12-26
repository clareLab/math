module

public import B0139.Polarization.BitError

@[expose] public section

namespace B0139

open Finset Real Matrix B0061

section Frozen

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {N : ℕ}

omit [DecidableEq 𝒴] in
theorem isLaw_uniformSource (C : Statements.BinaryInputSymmetricChannel 𝒴) :
    IsLaw (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) := by
  refine ⟨fun ω => mul_nonneg (by norm_num) (C.nonneg _ _), ?_⟩
  rw [Fintype.sum_prod_type, sum_zmod_two, ← mul_sum, ← mul_sum, C.sum_eq_one, C.sum_eq_one]
  norm_num

omit [DecidableEq 𝒴] in
theorem jointOutputLaw_zero (C : Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) {F : Finset (Fin N)} {i : Fin N} (hi : i ∉ F)
    (a : ZMod 2) (y : Fin N → 𝒴) :
    jointOutputLaw C B (F.erase i) i a 0 y = (1 / 2) ^ N *
      ∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = a),
        channelProd C x y := by
  unfold jointOutputLaw
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hc : ((B *ᵥ x) i = a ∧ (fun l : ↥(F.erase i) => (B *ᵥ x) l) = 0) ↔
      ((∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = a) := by
    rw [and_comm]
    refine and_congr ?_ Iff.rfl
    simp only [funext_iff, Pi.zero_apply, Subtype.forall, mem_erase]
    exact ⟨fun h l hl => h l ⟨ne_of_mem_of_not_mem hl hi, hl⟩, fun h l hl => h l hl.2⟩
  exact if_congr hc rfl rfl

omit [DecidableEq 𝒴] in
theorem sum_jointOutputLaw_zero (C : Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) {F : Finset (Fin N)} {i : Fin N} (hi : i ∉ F) :
    ∑ a, ∑ y, jointOutputLaw C B (F.erase i) i a 0 y = (1 / 2) ^ N *
      ((univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0)).card : ℝ) := by
  simp only [jointOutputLaw_zero C B hi, ← mul_sum]
  congr 1
  have hA : ∀ a : ZMod 2, ∑ y, ∑ x ∈ univ.filter
      (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = a), channelProd C x y =
      ((univ.filter (fun x : Fin N → ZMod 2 =>
        (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = a)).card : ℝ) := by
    intro a
    rw [sum_comm]
    simp only [sum_channelProd, sum_const, nsmul_eq_mul, mul_one]
  simp only [hA]
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin N → ZMod 2 => (B *ᵥ x) i) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun a _ => ?_
  rw [filter_filter]

theorem bitError_eq_sum_min (C : Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) {F : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ F) :
    bitError C B F i = ∑ z : ↥(F.erase i) → ZMod 2, ∑ y,
      min (jointOutputLaw C B (F.erase i) i 0 z y) (jointOutputLaw C B (F.erase i) i 1 z y) := by
  have hmass : ∑ a, ∑ z, ∑ y, jointOutputLaw C B (F.erase i) i a z y = 1 := by
    have h := sum_law (prodLaw fun _ : Fin N => fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2)
      (fun ω => ((B *ᵥ fun l => (ω l).1) i,
        ((fun l : ↥(F.erase i) => (B *ᵥ fun l => (ω l).1) l), fun l => (ω l).2)))
    rw [(isLaw_prodLaw fun _ => isLaw_uniformSource C).2] at h
    simp only [Fintype.sum_prod_type, law_eq_jointOutputLaw] at h
    exact h
  rw [sum_comm] at hmass
  simp only [sum_jointOutputLaw C hB, sum_jointOutputLaw_zero C B hi, sum_const, card_univ,
    nsmul_eq_mul] at hmass
  simp only [sum_min_jointOutputLaw C hB, sum_const, card_univ, nsmul_eq_mul]
  simp only [jointOutputLaw_zero C B hi]
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  simp only [← mul_min_of_nonneg _ _ hpos]
  unfold bitError
  simp only [← sum_div, min_div_div_right (Nat.cast_nonneg _)]
  rw [← mul_sum, ← mul_assoc]
  set c := ((univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0)).card : ℝ)
  have hc : c ≠ 0 := by
    intro h0
    rw [h0] at hmass
    norm_num at hmass
  rw [eq_comm, eq_div_iff hc]
  linear_combination (∑ y, min (∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 =>
      (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = 0), channelProd C x y)
    (∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 =>
      (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = 1), channelProd C x y)) * hmass

theorem bitError_le_grad (C : Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) {F : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ F) :
    bitError C B F i ≤
      grad (outputEntropy (p := 2) (fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2) B) i F := by
  rw [← condEntropy_eq_grad, Statements.condEntropy, entropy_eq_entropyNats,
    entropy_eq_entropyNats, ← sub_div, bitError_eq_sum_min C hB hi]
  have hP := isLaw_prodLaw fun _ : Fin N => isLaw_uniformSource C
  have h := log_two_mul_sum_min_le hP.1
    (fun ω : Fin N → ZMod 2 × 𝒴 => (B *ᵥ fun l => (ω l).1) i)
    (fun ω => ((fun l : ↥(F.erase i) => (B *ᵥ fun l => (ω l).1) l), fun l => (ω l).2))
  simp only [Fintype.sum_prod_type, law_eq_jointOutputLaw] at h
  have hl : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) := by
    push_cast
    exact Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl, mul_comm]
  push_cast at h ⊢
  exact h

end Frozen

end B0139
