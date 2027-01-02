module

public import B0209.MagicSquareRadius

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare Matrix
open scoped ComplexOrder

def inQuadruple (K : Fin 16) (s : SquareOutcome) : Bool := decide (∃ i, quadruple K i = s)

def firstWeight : Fin 16 → ℚ :=
  ![1/4, 1/40, 1/40, 1/40, 1/4, 21/40, 1/4, 1/40, 19/40, 1/2, 1/4, 1/40, 1/40, 1/4, 1/2, 1/20]

def secondWeight : Fin 16 → ℚ :=
  ![1/20, 3/40, 1/40, 3/40, 1/20, -1/40, 1/20, 1/40, -3/40, 0, -1/20, 1/40, 1/40, -1/20, 0, 1/20]

def orderTwoWeight : Fin 16 → ℚ :=
  ![367/1518, 15/506, 19/506, 1/33, 123/506, 829/1518, 367/1518, 59/1518, 119/253, 380/759,
    17/66, 29/759, 28/759, 196/759, 1/2, 19/253]

theorem quadruple_compatible : ∀ (K : Fin 16) (s t : SquareOutcome), inQuadruple K s = true →
    inQuadruple K t = true → squareConfusable s t := by decide +kernel

theorem firstWeight_sum : ∀ s : SquareOutcome, sixteenOutcome s →
    (∑ K, if inQuadruple K s = true then firstWeight K else 0) =
      (seventeenMultiplicity s : ℚ) - 1 / 5 := by decide +kernel

theorem secondWeight_sum : ∀ s : SquareOutcome, sixteenOutcome s →
    (∑ K, if inQuadruple K s = true then secondWeight K else 0) = (overlap s : ℚ) / 20 := by
  decide +kernel

theorem weight_totals : (∑ K, firstWeight K) = 69 / 20 ∧ (∑ K, secondWeight K) = 1 / 4 := by
  decide +kernel

theorem weight_positive : ∀ K, 0 < firstWeight K ∧ 0 < firstWeight K - secondWeight K / 40 := by
  decide +kernel

theorem orderTwoWeight_sum : ∀ s : SquareOutcome, sixteenOutcome s →
    1 / 6 * (1 - (overlap s : ℚ) * (1 / 6) / 4)⁻¹ +
      (∑ K, if inQuadruple K s = true then orderTwoWeight K else 0) =
      (seventeenMultiplicity s : ℚ) := by decide +kernel

theorem orderTwoWeight_total : (∑ K, orderTwoWeight K) = 5383 / 1518 := by decide +kernel

theorem orderTwoWeight_positive : ∀ K, 0 < orderTwoWeight K := by decide +kernel

theorem seventeenMultiplicity_le : ∀ s, seventeenMultiplicity s ≤ 2 := by decide +kernel

theorem sixteenOutcome_of_multiplicity {s : SquareOutcome} (h : 0 < seventeenMultiplicity s) :
    sixteenOutcome s := by
  by_contra hs
  simp [seventeenMultiplicity, hs] at h

def seventeenAuxiliary (x : SeventeenVertex) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : seventeenMultiplicity x.1 = 2 then
    single ⟨x.2.val, by have := x.2.isLt; omega⟩ ⟨x.2.val, by have := x.2.isLt; omega⟩ 1
  else 1

theorem seventeen_clone_membership {q κ : ℝ} {V : SquareOutcome → ℝ} (hq : 0 < q) (hκ : 0 < κ)
    (hw : SquareWitness q κ V)
    (hV : ∀ s, sixteenOutcome s → (seventeenMultiplicity s : ℝ) ≤ V s) :
    κ ∈ powerTraceValues q seventeenGraph.rel := by
  rw [seventeenGraph_eq]
  refine clone_witness (isCloneGraph_cloneGraph seventeenMultiplicity) (N := 2) (by norm_num)
    seventeenAuxiliary (fun x => ?_) (fun s k l hkl => ?_) (fun x => ?_) hq hκ hκ.le hw
    (fun s hs => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hV s (sixteenOutcome_of_multiplicity hs)) hκ.le)
  · unfold seventeenAuxiliary
    split_ifs
    · exact single_isStarProjection _
    · exact IsStarProjection.one _
  · have hk := k.isLt
    have hl := l.isLt
    have hv : k.val ≠ l.val := fun e => hkl (Fin.ext e)
    have hm := seventeenMultiplicity_le s
    unfold seventeenAuxiliary
    split_ifs with h
    · rw [single_mul_single_of_ne (h := show (⟨k.val, by omega⟩ : Fin 2) ≠ ⟨l.val, by omega⟩
        from fun e => hv (Fin.mk.inj_iff.mp e))]
    · exact absurd (by omega : seventeenMultiplicity s = 2) h
  · have hk := x.2.isLt
    have hm := seventeenMultiplicity_le x.1
    unfold seventeenAuxiliary
    split_ifs with h
    · rw [trace_single_eq_same, h]
      norm_num
    · have h1 : seventeenMultiplicity x.1 = 1 := by omega
      rw [trace_one, h1]
      norm_num

theorem sum_ite_rat (P : Fin 16 → Bool) (a b : Fin 16 → ℚ) (η : ℝ) :
    (∑ K, if P K = true then ((a K : ℝ) - η * (b K : ℝ)) else 0) =
      ((∑ K, if P K = true then a K else 0 : ℚ) : ℝ) -
        η * ((∑ K, if P K = true then b K else 0 : ℚ) : ℝ) := by
  rw [Rat.cast_sum, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  split_ifs <;> simp

theorem seventeen_radius_upper {a : ℝ} (ha : 1 < a) :
    petzRenyiRadius a seventeenGraph ≤ 17 / 4 - min 1 (a - 1)⁻¹ / 1024 := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨q, hqd⟩ : ∃ q, q = (a - 1)⁻¹ := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = min 1 q⁻¹ / 40 := ⟨_, rfl⟩
  have hmin : min 1 q = 40 * (q * δ) := by rw [hδd]; exact min_eq_forty_mul hq
  have hδ0 : 0 < δ := by rw [hδd]; exact div_pos (lt_min one_pos (inv_pos.mpr hq)) (by norm_num)
  have hδ1 : δ ≤ 1 / 40 := by rw [hδd]; linarith [min_le_left 1 q⁻¹]
  have hη1 : q * δ ≤ 1 / 40 := by
    have := min_le_left 1 q
    linarith
  have hη0 : 0 < q * δ := mul_pos hq hδ0
  have hx : ∀ j : ℕ, j ≤ 4 → 0 ≤ (j : ℝ) * δ / 4 ∧ (j : ℝ) * δ / 4 ≤ δ := fun j hj => by
    have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) hδ0.le) (by norm_num)
    · nlinarith
  have hlo : ∀ j : ℕ, j ≤ 4 → 1 + q * ((j : ℝ) * δ / 4) ≤ (1 - (j : ℝ) * δ / 4)⁻¹ ^ q :=
    fun j hj => rpow_inv_one_sub_lower hq (by linarith [(hx j hj).2])
  have hT : (1 - δ)⁻¹ ^ q ≤ 1 + 1600 / 1521 * (q * δ) :=
    rpow_inv_one_sub_upper hq hδ0.le hδ1 hη1
  let w : Fin 16 → ℝ := fun K => (firstWeight K : ℝ) - q * δ * (secondWeight K : ℝ)
  have hw : ∀ K, 0 < w K := fun K => by
    obtain ⟨h1, h2⟩ := weight_positive K
    have h1' : (0 : ℝ) < firstWeight K := by exact_mod_cast h1
    have h2' : (0 : ℝ) < firstWeight K - secondWeight K / 40 := by exact_mod_cast h2
    have he : w K = (1 - 40 * (q * δ)) * (firstWeight K : ℝ) +
        40 * (q * δ) * ((firstWeight K : ℝ) - secondWeight K / 40) := by
      simp only [w]
      ring
    rw [he]
    have h3 : 0 ≤ 1 - 40 * (q * δ) := by linarith
    nlinarith [mul_nonneg h3 h1'.le, mul_pos (by linarith : (0 : ℝ) < 40 * (q * δ)) h2']
  have hW := ((tilted_witness hδ0.le (by linarith) hq).smul hq
    (by norm_num : (0 : ℝ) < 1 / 5)).add
    (classical_witness hq w hw inQuadruple quadruple_compatible)
  have hsum : ∑ K, w K = 69 / 20 - q * δ / 4 := by
    simp only [w]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Rat.cast_sum, ← Rat.cast_sum,
      weight_totals.1, weight_totals.2]
    push_cast
    ring
  have hκ : 0 < 1 / 5 * ((1 - δ)⁻¹ ^ q + 3) + ∑ K, w K := by
    rw [hsum]
    have := Real.rpow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 - δ)) q
    linarith
  have hmem := seventeen_clone_membership hq hκ hW (fun s hs => by
    simp only [w]
    rw [sum_ite_rat, firstWeight_sum s hs, secondWeight_sum s hs]
    have hl := hlo (overlap s) (overlap_le s)
    push_cast
    nlinarith)
  refine (radius_le_of_mem ha (by rw [← hqd]; exact hmem)).trans ?_
  rw [hmin, hsum]
  linarith

theorem seventeen_radius_two : petzRenyiRadius 2 seventeenGraph ≤ 16114 / 3795 := by
  have hq1 : (0 : ℝ) < 1 := one_pos
  have hw : ∀ K, (0 : ℝ) < orderTwoWeight K := fun K => by
    exact_mod_cast orderTwoWeight_positive K
  have hW := ((tilted_witness (δ := 1 / 6) (by norm_num) (by norm_num) hq1).smul hq1
    (by norm_num : (0 : ℝ) < 1 / 6)).add
    (classical_witness hq1 (fun K => (orderTwoWeight K : ℝ)) hw inQuadruple quadruple_compatible)
  have hsum : ∑ K, (orderTwoWeight K : ℝ) = 5383 / 1518 := by
    rw [← Rat.cast_sum, orderTwoWeight_total]
    norm_num
  have hW' := hW.congr (κ' := 16114 / 3795) (by
      rw [hsum, Real.rpow_one]
      norm_num) (fun s => le_rfl)
  have hmem := seventeen_clone_membership hq1 (by norm_num) hW' (fun s hs => by
    rw [Real.rpow_one]
    have h := congrArg (fun x : ℚ => (x : ℝ)) (orderTwoWeight_sum s hs)
    push_cast at h ⊢
    simp only [apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_zero] at h
    linarith)
  exact radius_le_of_mem (by norm_num) (by rw [show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num]; exact hmem)

end B0209
