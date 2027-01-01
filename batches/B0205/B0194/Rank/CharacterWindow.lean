module

public import B0194.Rank.CharacterKernel
public import B0194.Rank.AmenableWindow

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E D ι κ α : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  (φ : MonoidAlgebra E G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ) (t : H)
  (ht : χ t = Multiplicative.ofAdd 1) (r : α → H) (T : Finset α)
  (A : α → Matrix ι κ E) (S U : Finset ℤ)

def characterWindow : Matrix (ι × S) (κ × U) (kernelDivisionRing φ χ) :=
  fun p q => ∑ g ∈ T, if q.2.val = p.2.val + (χ (r g)).toAdd then
    characterCoefficient φ χ t ht p.2.val (r g) (A g p.1 q.1) else 0

def characterMatrix : Matrix ι κ D :=
  fun i j => ∑ g ∈ T, φ (single (r g).val (A g i j))

variable (hs : ∀ g ∈ T, ∀ x ∈ S, x + (χ (r g)).toAdd ∈ U)

include hs in
theorem coefficientSum_characterWindow (i : ι) (j : κ) (x : S)
    (p : ℤ → Prop) [DecidablePred p] :
    coefficientSum (kernelDivisionRing φ χ).subtype (fun y : U => characterPower φ t y)
      (fun y => if p y then characterWindow φ χ t ht r T A S U (i, x) (j, y) else 0) =
      characterPower φ t x * ∑ g ∈ T,
        if p (x.val + (χ (r g)).toAdd) then φ (single (r g).val (A g i j)) else 0 := by
  unfold coefficientSum characterWindow
  have hsum (z : ℤ) (b : α → kernelDivisionRing φ χ) :
      (if p z then ∑ g ∈ T, b g else 0) = ∑ g ∈ T, if p z then b g else 0 := by
    by_cases h : p z <;> simp [h]
  simp only [hsum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  let z : U := ⟨x.val + (χ (r g)).toAdd, hs g hg x.val x.property⟩
  rw [Finset.sum_eq_single z]
  · change (kernelDivisionRing φ χ).subtype
      (if p z.val then (if z.val = x.val + (χ (r g)).toAdd then
        characterCoefficient φ χ t ht x.val (r g) (A g i j) else 0) else 0) *
        characterPower φ t z = _
    rw [ite_eq_left (show z.val = _ from rfl)]
    by_cases h : p (x.val + (χ (r g)).toAdd)
    · rw [ite_eq_left h, ite_eq_left h]
      exact characterCoefficient_mul φ χ t ht _ _ _
    · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_mul, mul_zero]
  · intro y _ hy
    have hh : y.val ≠ x.val + (χ (r g)).toAdd := fun h => hy (Subtype.ext h)
    simp [hh]
  · simp

include hs in
theorem coefficientSum_characterMatrix (i : ι) (j : κ) (x : S) :
    coefficientSum (kernelDivisionRing φ χ).subtype (fun y : U => characterPower φ t y)
      (fun y => characterWindow φ χ t ht r T A S U (i, x) (j, y)) =
        characterPower φ t x * characterMatrix φ r T A i j := by
  simpa only [ite_true, characterMatrix] using
    coefficientSum_characterWindow φ χ t ht r T A S U hs i j x (fun _ => True)

include hs in
theorem characterWindow_bounds [Fintype ι] [Fintype κ]
    (hf : IsHughesFree E G D φ) (hg : H.FG) (hc : Function.Surjective χ) :
    S.card * rowRank (characterMatrix φ r T A) ≤ rowRank (characterWindow φ χ t ht r T A S U) ∧
    rowRank (characterWindow φ χ t ht r T A S U) ≤ U.card * rowRank (characterMatrix φ r T A) := by
  simpa only [Fintype.card_coe] using
    coefficient_rank_bounds (kernelDivisionRing φ χ).subtype
      (fun x : S => characterPower φ t x) (fun y : U => characterPower φ t y)
      (characterMatrix φ r T A) (characterWindow φ χ t ht r T A S U)
      (coefficientSum_characterMatrix φ χ t ht r T A S U hs)
      (characterPower_independent φ χ t hf hg hc ht S)
      (characterPower_independent φ χ t hf hg hc ht U)

theorem le_of_window_comparison {a b : ℕ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ s u : ℕ, 0 < s ∧ (u : ℝ) ≤ (1 + δ) * s ∧ s * a ≤ u * b) :
    a ≤ b := by
  suffices (a : ℝ) ≤ b by exact_mod_cast this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (b + 1)
  have he : δ * (b + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s, u, hs, hu, hl⟩ := h δ hd
  have hh := window_comparison (by exact_mod_cast hs) hu (Nat.cast_nonneg b)
    (a := (a : ℝ)) le_rfl (by exact_mod_cast hl)
  linarith

end B0194
