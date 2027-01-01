module

public import B0194.Rank.AmenableWindow
public import B0194.Rank.IndicableProducts
public import Mathlib.RingTheory.OreLocalization.Ring

@[expose] public noncomputable section

namespace B0194

open Module
open scoped Classical nonZeroDivisors

def LeftOre (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, b ≠ 0 → ∃ s r : R, s ≠ 0 ∧ s * a = r * b

theorem LeftOre.oreSet {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    (h : LeftOre R) : Nonempty (OreLocalization.OreSet R⁰) := by
  apply OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro a b
  obtain ⟨s, r, hs, he⟩ := h a b (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  exact ⟨r, ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩, he⟩

variable {G E : Type*} [Group G] [DivisionRing E]

theorem IsAmenable.leftOre (ha : IsAmenable G) [NoZeroDivisors (MonoidAlgebra E G)] :
    LeftOre (MonoidAlgebra E G) := by
  intro a b hb
  let A : Mat (MonoidAlgebra E G) 2 1 := fun i _ => if i = 0 then a else b
  obtain ⟨S, U, hn, _, hu, hs⟩ := ha.exists_window A (show (0 : ℝ) < 1 / 2 by norm_num)
  have hc : U.card < 2 * S.card := by
    have hp : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
    exact_mod_cast (show (U.card : ℝ) < 2 * S.card by linarith)
  have hli : ¬ LinearIndependent E (windowMatrix A S U) := by
    intro hi
    have hl := hi.fintype_card_le_finrank
    simp only [finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, one_mul] at hl
    exact hc.not_ge hl
  obtain ⟨c, hz, ⟨i, x⟩, hx⟩ := Fintype.not_linearIndependent_iff.mp hli
  let d := fun j : Fin 2 => windowElement S (fun y => c (j, y))
  have hd : d i ≠ 0 := by
    intro he
    exact hx (congrFun (windowElement_eq_zero he) x)
  have he : d 0 * a + d 1 * b = 0 := by
    have h := congrArg (windowRow U (0 : Fin 1)) hz
    rw [map_sum, map_zero, Fintype.sum_prod_type] at h
    simp only [windowRow_smul_eq hs, Fin.sum_univ_two, A, ite_true, one_ne_zero,
      ite_false] at h
    change (∑ y : S, MonoidAlgebra.single y.val⁻¹ (c (0, y))) * a +
      (∑ y : S, MonoidAlgebra.single y.val⁻¹ (c (1, y))) * b = 0
    simpa only [Finset.sum_mul] using h
  refine ⟨d 0, -d 1, ?_, by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left he⟩
  intro h
  rw [h, zero_mul, zero_add] at he
  have hb' := (mul_eq_zero.mp he).resolve_right hb
  apply hd
  fin_cases i
  · exact h
  · exact hb'

end B0194
