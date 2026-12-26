module

public import B0139.Entropy.Family
public import B0139.Coupling.PairingDistance

@[expose] public section

namespace B0139

open Finset Real
open scoped symmDiff

variable {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] {n : ℕ}

theorem disjSum_union_disjSum' (I I' J J' : Finset (Fin n)) :
    I.disjSum J ∪ I'.disjSum J' = (I ∪ I').disjSum (J ∪ J') := by
  ext x
  rcases x with a | b <;> simp

theorem disjSum_inter_disjSum' (I I' J J' : Finset (Fin n)) :
    I.disjSum J ∩ I'.disjSum J' = (I ∩ I').disjSum (J ∩ J') := by
  ext x
  rcases x with a | b <;> simp

theorem disjSum_empty_empty : (∅ : Finset (Fin n)).disjSum (∅ : Finset (Fin n)) = ∅ := by
  ext x
  rcases x with a | b <;> simp

theorem card_symmDiff_eq_real (J J' : Finset (Fin n)) :
    ((J ∆ J').card : ℝ) = 2 * (J ∪ J').card - J.card - J'.card := by
  have h1 := B0034.card_symmDiff_add_card_inter J J'
  have h2 := card_union_add_card_inter J J'
  have h3 : ((J ∆ J').card : ℝ) + (J ∩ J').card = (J ∪ J').card := by exact_mod_cast h1
  have h4 : ((J ∪ J').card : ℝ) + (J ∩ J').card = J.card + J'.card := by exact_mod_cast h2
  linarith

theorem setEntropy_eq_of_le {ι : Type*} [DecidableEq ι] {P : Ω → ℝ} (T : Ω → ι → α)
    (hP : IsLaw P) [Nonempty α] (K : Finset ι)
    (hK : setEntropy P T K = K.card * log (Fintype.card α)) {A : Finset ι} (hA : A ⊆ K) :
    setEntropy P T A = A.card * log (Fintype.card α) := by
  have hle : ∀ B : Finset ι, setEntropy P T B ≤ B.card * log (Fintype.card α) := by
    intro B
    have h := entropyNats_le_log_card hP (fun ω => fun i : B => T ω i)
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, log_pow] at h
    exact h
  have h1 := setEntropy_union_le T hP A (K \ A)
  rw [union_sdiff_of_subset hA, hK] at h1
  have h2 := hle (K \ A)
  have h3 := hle A
  have h4 : ((K \ A).card : ℝ) = K.card - A.card := by
    rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA)]
  rw [h4, sub_mul] at h2
  linarith

variable {P : Ω → ℝ} (T : Ω → Fin n ⊕ Fin n → α) (hP : IsLaw P) {L : ℝ} (hL : 0 < L)
  (hX : ∀ I : Finset (Fin n), setEntropy P T (I.disjSum ∅) = I.card * L)
  (hY : ∀ J : Finset (Fin n), setEntropy P T ((∅ : Finset (Fin n)).disjSum J) = J.card * L)

include hX in
theorem setDist_left (I I' : Finset (Fin n)) :
    setDist T P (I.disjSum ∅) (I'.disjSum ∅) = (I ∆ I').card * L := by
  unfold setDist
  rw [disjSum_union_disjSum', union_empty, hX, hX, hX, card_symmDiff_eq_real]
  ring

include hY in
theorem setDist_right (J J' : Finset (Fin n)) :
    setDist T P ((∅ : Finset (Fin n)).disjSum J) ((∅ : Finset (Fin n)).disjSum J') =
      (J ∆ J').card * L := by
  unfold setDist
  rw [disjSum_union_disjSum', union_empty, hY, hY, hY, card_symmDiff_eq_real]
  ring

include hP hL hX hY in
noncomputable def entropicPairing : PairingDistance n where
  d I J := setDist T P (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) / L
  abs_card_sub_le I J := by
    rw [le_div_iff₀ hL]
    unfold setDist
    rw [disjSum_union_disjSum', union_empty, empty_union, hX, hY]
    have h1 := setEntropy_mono T hP.1 (show I.disjSum ∅ ⊆ I.disjSum J by
      intro x hx
      rcases x with a | b <;> simp_all)
    have h2 := setEntropy_mono T hP.1 (show (∅ : Finset (Fin n)).disjSum J ⊆ I.disjSum J by
      intro x hx
      rcases x with a | b <;> simp_all)
    rw [hX] at h1
    rw [hY] at h2
    rcases abs_cases ((I.card : ℝ) - J.card) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  empty := by
    unfold setDist
    rw [disjSum_empty_empty, union_empty, setEntropy_empty T hP]
    simp
  inter_add_union I I' J J' := by
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hL]
    unfold setDist
    simp only [disjSum_union_disjSum', union_empty, empty_union, hX, hY]
    have h := setEntropy_union_add_inter T hP (I.disjSum J) (I'.disjSum J')
    rw [disjSum_union_disjSum', disjSum_inter_disjSum'] at h
    have c1 : ((I ∩ I').card : ℝ) + (I ∪ I').card = I.card + I'.card := by
      have := card_union_add_card_inter I I'
      have h' : ((I ∪ I').card : ℝ) + (I ∩ I').card = I.card + I'.card := by exact_mod_cast this
      linarith
    have c2 : ((J ∩ J').card : ℝ) + (J ∪ J').card = J.card + J'.card := by
      have := card_union_add_card_inter J J'
      have h' : ((J ∪ J').card : ℝ) + (J ∩ J').card = J.card + J'.card := by exact_mod_cast this
      linarith
    have c1L : ((I ∩ I').card : ℝ) * L + (I ∪ I').card * L = I.card * L + I'.card * L := by
      rw [← add_mul, ← add_mul, c1]
    have c2L : ((J ∩ J').card : ℝ) * L + (J ∪ J').card * L = J.card * L + J'.card * L := by
      rw [← add_mul, ← add_mul, c2]
    linarith
  le_add_card I J J' := by
    have h := setDist_triangle T hP (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J)
      ((∅ : Finset (Fin n)).disjSum J')
    rw [setDist_right T hY] at h
    rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']
    linarith
  card_le_add I J J' := by
    have h := setDist_triangle T hP ((∅ : Finset (Fin n)).disjSum J) (I.disjSum ∅)
      ((∅ : Finset (Fin n)).disjSum J')
    rw [setDist_right T hY, setDist_comm T P _ (I.disjSum ∅)] at h
    rw [← add_div, le_div_iff₀ hL]
    linarith
  card_le_add_add I I' J J' := by
    have h1 := setDist_triangle T hP (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J)
      (I'.disjSum ∅)
    have h2 := setDist_triangle T hP ((∅ : Finset (Fin n)).disjSum J)
      ((∅ : Finset (Fin n)).disjSum J') (I'.disjSum ∅)
    rw [setDist_left T hX] at h1
    rw [setDist_right T hY,
      setDist_comm T P ((∅ : Finset (Fin n)).disjSum J') (I'.disjSum ∅)] at h2
    have e1 : setDist T P (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) / L * L =
        setDist T P (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) := div_mul_cancel₀ _ hL.ne'
    have e2 : setDist T P (I'.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J') / L * L =
        setDist T P (I'.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J') := div_mul_cancel₀ _ hL.ne'
    have h3 : ((I ∆ I').card : ℝ) * L ≤ (setDist T P (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J)
        / L + (J ∆ J').card + setDist T P (I'.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J') / L)
          * L := by
      rw [add_mul, add_mul, e1, e2]
      linarith
    exact le_of_mul_le_mul_right h3 hL

end B0139
