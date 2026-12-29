module

public import B0174.Block.Greedy
public import B0174.Graded.Hypothesis
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

namespace B0174

open Matrix Module Statements Submodule

noncomputable section

variable {s m w : ℕ}

def validCounts (M : Matrix (Fin s × Fin m) (Fin w) ℂ) : Set (Fin s → ℝ) :=
  {v | ∃ e : Fin w ↪ Fin s × Fin m, (M.submatrix e id).det ≠ 0 ∧
    v = countVec (Finset.univ.map e)}

theorem sum_countVec (e : Fin w ↪ Fin s × Fin m) (I : Finset (Fin s)) :
    ∑ i ∈ I, countVec (Finset.univ.map e) i =
      ((Finset.univ.filter fun a => (e a).1 ∈ I).card : ℝ) := by
  unfold countVec
  rw [← Nat.cast_sum]
  congr 1
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ.map e).filter fun k => k.1 ∈ I)
    (t := I) (f := Prod.fst) (fun k hk => (Finset.mem_filter.mp hk).2)
  have h2 : ((Finset.univ.map e).filter fun k => k.1 ∈ I).card =
      (Finset.univ.filter fun a => (e a).1 ∈ I).card := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [← h2, h]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  ext k
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨⟨hk, by rw [h]; exact hi⟩, h⟩
  · rintro ⟨⟨hk, _⟩, h⟩
    exact ⟨hk, h⟩

theorem sum_countVec_univ (e : Fin w ↪ Fin s × Fin m) :
    ∑ i, countVec (Finset.univ.map e) i = w := by
  rw [sum_countVec]
  simp

theorem finrank_inf_blockSpan (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (I : Finset (Fin s)) :
    finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ blockSpan I) +
      finrank ℂ ↥(rowSpace M {k : Fin s × Fin m | k.1 ∉ I}) = w := by
  rw [blockSpan_eq_vanishing]
  exact finrank_inf_vanishing M hM _

theorem finrank_inf_le_sum_countVec (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (e : Fin w ↪ Fin s × Fin m) (he : (M.submatrix e id).det ≠ 0) (I : Finset (Fin s)) :
    (finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ blockSpan I) : ℝ) ≤
      ∑ i ∈ I, countVec (Finset.univ.map e) i := by
  rw [sum_countVec]
  have h1 := finrank_inf_blockSpan M hM I
  have h2 := card_filter_mem_le M e he {k : Fin s × Fin m | k.1 ∉ I}
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun a : Fin w => (e a).1 ∈ I)
  simp only [Finset.card_univ, Fintype.card_fin, Set.mem_ofPred_eq] at h2 h3
  exact_mod_cast (by omega : finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ blockSpan I) ≤
    (Finset.univ.filter fun a => (e a).1 ∈ I).card)

theorem symDim_blockSpan_eq (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (I : Finset (Fin s)) :
    (symDim (LinearMap.range M.mulVecLin) (blockSpan I) : ℝ) =
      w + m * I.card - 2 * finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ blockSpan I) := by
  have h1 : finrank ℂ ↥(LinearMap.range M.mulVecLin) = w := hM
  have h2 := finrank_blockSpan (m := m) I
  have h3 := finrank_inf_le_left (LinearMap.range M.mulVecLin) (blockSpan (m := m) I)
  have h4 := finrank_inf_le_right (LinearMap.range M.mulVecLin) (blockSpan (m := m) I)
  unfold symDim
  rw [h1, h2] at *
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem convexHull_validCounts_subset (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (I : Finset (Fin s)) :
    convexHull ℝ (validCounts M) ⊆ {x | ∑ i, x i = w ∧
      (finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ blockSpan I) : ℝ) ≤ ∑ i ∈ I, x i} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨sum_countVec_univ e, finrank_inf_le_sum_countVec M hM e he I⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.1, hy.1]
      rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith [hx.2, hy.2]

theorem sum_min_le_symDim (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (x : Fin s → ℝ) (hx : x ∈ convexHull ℝ (validCounts M)) (I : Finset (Fin s)) :
    ∑ i, min (x i) (m - x i) ≤ (symDim (LinearMap.range M.mulVecLin) (blockSpan I) : ℝ) := by
  obtain ⟨hsum, hge⟩ := convexHull_validCounts_subset M hM I hx
  rw [symDim_blockSpan_eq M hM]
  have h1 : ∑ i, min (x i) (m - x i) ≤ ∑ i, (if i ∈ I then (m - x i) else x i) :=
    Finset.sum_le_sum fun i _ => by
      split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
  have h2 : ∑ i, (if i ∈ I then ((m : ℝ) - x i) else x i) =
      m * I.card - ∑ i ∈ I, x i + (∑ i, x i - ∑ i ∈ I, x i) := by
    have e : ∀ i, (if i ∈ I then ((m : ℝ) - x i) else x i) =
        x i + (if i ∈ I then ((m : ℝ) - 2 * x i) else 0) := by
      intro i
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [h2, hsum] at h1
  linarith

end

end B0174
