module

public import B0194.Rank.CharacterWindow
public import B0194.Rank.PermutationRows

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E D ι κ α C : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  [Group C] (φ : MonoidAlgebra E G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  (r : α → H) (T : Finset α) (A : α → Matrix ι κ E) (b : Multiplicative ℤ →* C)

def cyclicMatrix : Matrix (ι × C) (κ × C) D :=
  fun p q => ∑ g ∈ T, if b (χ (r g)) * q.2 = p.2 then
    φ (single (r g).val (A g p.1 q.1)) else 0

def characterCopies (t : H) (ht : χ t = Multiplicative.ofAdd 1) (S U : Finset ℤ) :
    Matrix ((ι × C) × S) ((κ × C) × U) (kernelDivisionRing φ χ) :=
  permutedCopies (fun x : S => b (Multiplicative.ofAdd x.val))
    (fun y : U => b (Multiplicative.ofAdd y.val)) (characterWindow φ χ t ht r T A S U)

theorem coefficientSum_cyclicMatrix (t : H) (ht : χ t = Multiplicative.ofAdd 1)
    (S U : Finset ℤ) (hs : ∀ g ∈ T, ∀ x ∈ S, x + (χ (r g)).toAdd ∈ U)
    (i : ι × C) (j : κ × C) (x : S) :
    coefficientSum (kernelDivisionRing φ χ).subtype (fun y : U => characterPower φ t y)
        (fun y => characterCopies φ χ r T A b t ht S U (i, x) (j, y)) =
      characterPower φ t x * cyclicMatrix φ χ r T A b i j := by
  let p := fun y : ℤ => b (Multiplicative.ofAdd y) * j.2 = b (Multiplicative.ofAdd x.val) * i.2
  refine (coefficientSum_characterWindow φ χ t ht r T A S U hs i.1 j.1 x p).trans ?_
  unfold cyclicMatrix
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : p (x.val + (χ (r g)).toAdd) ↔ b (χ (r g)) * j.2 = i.2 := by
    change b (Multiplicative.ofAdd x.val * χ (r g)) * j.2 =
      b (Multiplicative.ofAdd x.val) * i.2 ↔ _
    rw [map_mul, mul_assoc, mul_right_inj]
  simp only [h]

variable [Fintype ι] [Fintype κ] [Fintype C]

theorem cyclicMatrix_bounds (hf : IsHughesFree E G D φ) (hg : H.FG)
    (hc : Function.Surjective χ) (δ : ℝ) (hd : 0 < δ) :
    ∃ s u : ℕ, 0 < s ∧ (u : ℝ) ≤ (1 + δ) * s ∧
      s * rowRank (cyclicMatrix φ χ r T A b) ≤ u * (Fintype.card C *
        rowRank (characterMatrix φ r T A)) ∧
      s * (Fintype.card C * rowRank (characterMatrix φ r T A)) ≤
        u * rowRank (cyclicMatrix φ χ r T A b) := by
  obtain ⟨t, ht⟩ := hc (Multiplicative.ofAdd 1)
  obtain ⟨S, U, hn, hu, hw⟩ := exists_character_window χ (T.image r) hd
  have hs : ∀ g ∈ T, ∀ x ∈ S, x + (χ (r g)).toAdd ∈ U :=
    fun g h => hw _ (Finset.mem_image_of_mem r h)
  obtain ⟨hl, hr⟩ := characterWindow_bounds φ χ t ht r T A S U hs hf hg hc
  have h := coefficient_rank_bounds (kernelDivisionRing φ χ).subtype
    (fun x : S => characterPower φ t x) (fun y : U => characterPower φ t y)
    (cyclicMatrix φ χ r T A b) (characterCopies φ χ r T A b t ht S U)
    (coefficientSum_cyclicMatrix φ χ r T A b t ht S U hs)
    (characterPower_independent φ χ t hf hg hc ht S)
    (characterPower_independent φ χ t hf hg hc ht U)
  rw [characterCopies, rowRank_permutedCopies, Fintype.card_coe, Fintype.card_coe] at h
  refine ⟨_, _, hn.card_pos, hu, h.1.trans ?_, le_trans ?_ h.2⟩
  · rw [mul_left_comm U.card]
    exact Nat.mul_le_mul_left _ hr
  · rw [mul_left_comm S.card]
    exact Nat.mul_le_mul_left _ hl

theorem rowRank_cyclicMatrix (hf : IsHughesFree E G D φ) (hg : H.FG)
    (hc : Function.Surjective χ) :
    rowRank (cyclicMatrix φ χ r T A b) = Fintype.card C * rowRank (characterMatrix φ r T A) := by
  apply le_antisymm <;> apply le_of_window_comparison <;> intro δ hd <;>
    obtain ⟨s, u, hs, hu, hl, hr⟩ := cyclicMatrix_bounds φ χ r T A b hf hg hc δ hd
  · exact ⟨s, u, hs, hu, hl⟩
  · exact ⟨s, u, hs, hu, hr⟩

end B0194
