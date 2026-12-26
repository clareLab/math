module

public import B0140.Statements.Main
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0140

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

def parityTable (E X : Finset L) : ℝ := if (X ∩ E).card % 2 = 1 then 1 else 0

def characterTable (E X : Finset L) : ℝ := ∏ x ∈ E, if x ∈ X then -1 else 1

def fourierCoefficient (t : Finset L → ℝ) (E : Finset L) : ℝ :=
  ∑ Y, t Y * characterTable E Y

omit [Fintype L] in
theorem characterTable_eq (E X : Finset L) : characterTable E X = 1 - 2 * parityTable E X := by
  have h : characterTable E X = (-1) ^ (X ∩ E).card := by
    unfold characterTable
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.inter_comm]
  rw [h, parityTable]
  rcases Nat.mod_two_eq_zero_or_one (X ∩ E).card with he | ho
  · rw [(Nat.even_iff.mpr he).neg_one_pow]
    norm_num [he]
  · rw [(Nat.odd_iff.mpr ho).neg_one_pow]
    norm_num [ho]

omit [Fintype L] in
theorem characterTable_empty (E : Finset L) : characterTable E ∅ = 1 := by
  simp [characterTable]

theorem sum_characterTable_mul (X Y : Finset L) :
    ∑ E : Finset L, characterTable E X * characterTable E Y =
      if X = Y then 2 ^ Fintype.card L else 0 := by
  have h1 : ∀ E : Finset L, characterTable E X * characterTable E Y =
      ∏ x ∈ E, (if (x ∈ X ↔ x ∈ Y) then (1 : ℝ) else -1) := by
    intro E
    unfold characterTable
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [hx, hy]
  simp only [h1]
  have h2 := Finset.prod_add (fun x => if (x ∈ X ↔ x ∈ Y) then (1 : ℝ) else -1) (fun _ => 1)
    Finset.univ
  simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ] at h2
  rw [← h2]
  split_ifs with hXY
  · subst hXY
    norm_num [Finset.prod_const, Finset.card_univ]
  · obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ X ↔ x ∈ Y) := by
      by_contra hc
      exact hXY (Finset.ext fun x => not_not.mp fun h => hc ⟨x, h⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

theorem fourier_inversion (t : Finset L → ℝ) (X : Finset L) :
    t X = ((2 : ℝ) ^ Fintype.card L)⁻¹ *
      ∑ E : Finset L, fourierCoefficient t E * characterTable E X := by
  have h : ∑ E : Finset L, fourierCoefficient t E * characterTable E X =
      ∑ Y, t Y * ∑ E : Finset L, characterTable E Y * characterTable E X := by
    simp only [fourierCoefficient, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun E _ => by ring
  have hN : (2 : ℝ) ^ Fintype.card L ≠ 0 := by positivity
  rw [h]
  simp only [sum_characterTable_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  field_simp

theorem characterTable_compl (E X : Finset L) :
    characterTable E Xᶜ = (-1) ^ E.card * characterTable E X := by
  unfold characterTable
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : x ∈ X <;> simp [hx]

theorem fourierCoefficient_odd {t : Finset L → ℝ} (ht : ∀ X, t Xᶜ = t X) {E : Finset L}
    (hE : E.card % 2 = 1) : fourierCoefficient t E = 0 := by
  have h := Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl)
    (fun Y : Finset L => t Yᶜ * characterTable E Yᶜ) (fun Y => t Y * characterTable E Y)
    fun _ => rfl
  simp only [ht, characterTable_compl, (Nat.odd_iff.mpr hE).neg_one_pow] at h
  have h' : ∑ Y, t Y * (-1 * characterTable E Y) = -fourierCoefficient t E := by
    rw [fourierCoefficient, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun Y _ => by ring
  rw [h', fourierCoefficient] at h
  rw [fourierCoefficient]
  linarith

theorem mem_span_parityTable {t : Finset L → ℝ} (ht : IsSymTable t) :
    t ∈ Submodule.span ℝ {s | ∃ E : Finset L, E.Nonempty ∧ E.card % 2 = 0 ∧ s = parityTable E} := by
  have hN : (2 : ℝ) ^ Fintype.card L ≠ 0 := by positivity
  have hsum : ∑ E : Finset L, fourierCoefficient t E = 0 := by
    have h := fourier_inversion t ∅
    simp only [characterTable_empty, mul_one, ht.1] at h
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact absurd (inv_eq_zero.mp h0) hN
    · exact h0
  have hexp : t = ∑ E : Finset L,
      (-2 * ((2 : ℝ) ^ Fintype.card L)⁻¹ * fourierCoefficient t E) • parityTable E := by
    funext X
    rw [fourier_inversion t X, Finset.sum_apply]
    simp only [characterTable_eq, Pi.smul_apply, smul_eq_mul]
    have e : ∑ E : Finset L, fourierCoefficient t E * (1 - 2 * parityTable E X) =
        ∑ E : Finset L, fourierCoefficient t E -
          ∑ E : Finset L, 2 * (fourierCoefficient t E * parityTable E X) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun E _ => by ring
    rw [e, hsum, zero_sub, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun E _ => by ring
  rw [hexp]
  refine Submodule.sum_mem _ fun E _ => ?_
  by_cases hE : E.Nonempty ∧ E.card % 2 = 0
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨E, hE.1, hE.2, rfl⟩)
  · have h0 : (-2 * ((2 : ℝ) ^ Fintype.card L)⁻¹ * fourierCoefficient t E) • parityTable E = 0 := by
      rcases E.eq_empty_or_nonempty with rfl | hne
      · funext X
        simp [parityTable]
      · have hodd : E.card % 2 = 1 := by
          have h2 : ¬ E.card % 2 = 0 := fun h => hE ⟨hne, h⟩
          omega
        rw [fourierCoefficient_odd ht.2 hodd, mul_zero, zero_smul]
    rw [h0]
    exact Submodule.zero_mem _

end B0140
