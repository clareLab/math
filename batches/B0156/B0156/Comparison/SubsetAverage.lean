module

public import B0156.Graph.KronReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ}

lemma filter_not_mem_not_mem_mem {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (univ.filter fun S : Finset (Fin n) => x ∉ S ∧ y ∉ S ∧ z ∈ S) =
      (univ \ {x, y, z}).powerset.image (insert z) := by
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨S.erase z, fun t ht => ?_, insert_erase hz⟩
    rw [mem_sdiff]
    refine ⟨mem_univ t, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hx (mem_of_mem_erase ht)
    · exact hy (mem_of_mem_erase ht)
    · exact (ne_of_mem_erase ht) rfl
  · rintro ⟨T, hT, rfl⟩
    have hxT : x ∉ T := fun h => (mem_sdiff.mp (hT h)).2 (by simp)
    have hyT : y ∉ T := fun h => (mem_sdiff.mp (hT h)).2 (by simp)
    refine ⟨?_, ?_, mem_insert_self z T⟩
    · rw [mem_insert]
      rintro (h | h)
      · exact hxz h
      · exact hxT h
    · rw [mem_insert]
      rintro (h | h)
      · exact hyz h
      · exact hyT h

lemma card_filter_not_mem_not_mem_mem {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    8 * (univ.filter fun S : Finset (Fin n) => x ∉ S ∧ y ∉ S ∧ z ∈ S).card = 2 ^ n := by
  rw [filter_not_mem_not_mem_mem hxy hxz hyz]
  have hinj : Set.InjOn (insert z) ((univ \ {x, y, z}).powerset : Set (Finset (Fin n))) := by
    intro T₁ h₁ T₂ h₂ h
    have hz₁ : z ∉ T₁ := fun hz => (mem_sdiff.mp (mem_powerset.mp h₁ hz)).2 (by simp)
    have hz₂ : z ∉ T₂ := fun hz => (mem_sdiff.mp (mem_powerset.mp h₂ hz)).2 (by simp)
    rw [← erase_insert hz₁, ← erase_insert hz₂]
    exact congrArg (fun T => T.erase z) h
  rw [card_image_of_injOn hinj, card_powerset, card_univ_sdiff, Fintype.card_fin]
  have h3 : ({x, y, z} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy, hxz]), card_insert_of_notMem (by simp [hyz]),
      card_singleton]
  have hn : 3 ≤ n := by
    rw [← h3]
    exact (card_le_univ _).trans (Fintype.card_fin n).le
  rw [h3, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn]

lemma sum_filter_not_mem_not_mem_mem {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : ℝ) :
    (2 : ℝ) ^ n * a =
      8 * ∑ S : Finset (Fin n), if x ∉ S ∧ y ∉ S ∧ z ∈ S then a else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast (card_filter_not_mem_not_mem_mem hxy hxz hyz).symm

section Comparison

variable {v w d r : Fin n → Fin n → ℝ} {Φ W : Finset (Fin n) → Fin n → Fin n → ℝ}

theorem sum_mul_le_of_distance_bounds (hv : IsWeight v) (hw : IsWeight w)
    (hd : ∀ x y, 0 ≤ d x y) (hr : ∀ x y, 0 ≤ r x y)
    (hrd : ∀ x y, r x y ^ 2 = d x y) (htri : ∀ x y z, r x y ≤ 2 * r x z + r y z)
    (hΦ : ∀ S x y, 0 ≤ Φ S x y)
    (hleft : ∀ S x y z, x ∉ S → y ∉ S → z ∈ S → (r x z - r y z) ^ 2 ≤ 2 * Φ S x y)
    (hright : ∀ S x y, x ∉ S → y ∉ S → Φ S x y ≤ 4 * d x y)
    (hW : ∀ S x y, 0 ≤ W S x y) (hWS : ∀ S x y, x ∈ S ∨ y ∈ S → W S x y = 0)
    (henergy : ∀ S, ∑ x, ∑ y, restrictWeight v Sᶜ x y * Φ S x y ≤
      ∑ x, ∑ y, W S x y * Φ S x y)
    (hWd : ∀ S, ∑ x, ∑ y, W S x y * d x y ≤ ∑ x, ∑ y, w x y * d x y)
    (hdeg : ∀ x, degree v x ≤ degree w x) :
    ∑ x, ∑ y, v x y * d x y ≤ 146 * ∑ x, ∑ y, w x y * d x y := by
  have hz : ∀ x, ∃ z, (∀ y, y ≠ x → d x z ≤ d x y) ∧ (z ≠ x ∨ ∀ y, y = x) := by
    intro x
    by_cases hne : (univ.erase x).Nonempty
    · obtain ⟨z, hz, hmin⟩ := (univ.erase x).exists_min_image (d x) hne
      exact ⟨z, fun y hy => hmin y (mem_erase.mpr ⟨hy, mem_univ y⟩), Or.inl (ne_of_mem_erase hz)⟩
    · refine ⟨x, fun y hy => absurd ⟨y, mem_erase.mpr ⟨hy, mem_univ y⟩⟩ hne, Or.inr fun y => ?_⟩
      by_contra h
      exact hne ⟨y, mem_erase.mpr ⟨h, mem_univ y⟩⟩
  choose z hzmin hzne using hz
  obtain ⟨P, hP⟩ : ∃ P : Fin n → Fin n → ℝ, P = fun x y =>
      ∑ S : Finset (Fin n), if x ∉ S ∧ y ∉ S then Φ S x y else 0 := ⟨_, rfl⟩
  have hP0 : ∀ x y, 0 ≤ P x y := by
    intro x y
    rw [hP]
    refine sum_nonneg fun S _ => ?_
    split_ifs
    · exact hΦ S x y
    · exact le_refl 0
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hpoint : ∀ x y, (2 : ℝ) ^ n * (v x y * d x y) ≤
      (2 : ℝ) ^ n * (18 * (v x y * d x (z x))) + 32 * (v x y * P x y) := by
    intro x y
    have hvxy := hv.2.1 x y
    by_cases hyx : y = x
    · rw [hyx, hv.2.2]
      simp
    by_cases hyz : y = z x
    · rw [← hyz]
      have h3 : 0 ≤ (2 : ℝ) ^ n * (v x y * d x y) :=
        mul_nonneg h2n.le (mul_nonneg hvxy (hd x y))
      have h4 : 0 ≤ v x y * P x y := mul_nonneg hvxy (hP0 x y)
      linarith
    have hzx : z x ≠ x := (hzne x).resolve_right fun h => hyx (h y)
    have hbound : d x y ≤ 18 * d x (z x) + 2 * (r y (z x) - r x (z x)) ^ 2 := by
      have h1 := htri x y (z x)
      have hsq := mul_self_le_mul_self (hr x y)
        (show r x y ≤ 3 * r x (z x) + (r y (z x) - r x (z x)) by linarith)
      rw [← hrd x y, ← hrd x (z x)]
      nlinarith [sq_nonneg (3 * r x (z x) - (r y (z x) - r x (z x)))]
    have havg : (2 : ℝ) ^ n * (2 * (r y (z x) - r x (z x)) ^ 2) ≤ 32 * P x y := by
      rw [sum_filter_not_mem_not_mem_mem (Ne.symm hyx) (Ne.symm hzx) hyz, hP,
        show (32 : ℝ) = 8 * 4 by norm_num, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_sum]
      refine sum_le_sum fun S _ => ?_
      by_cases hS : x ∉ S ∧ y ∉ S ∧ z x ∈ S
      · rw [ite_eq_left hS, ite_eq_left (show x ∉ S ∧ y ∉ S from ⟨hS.1, hS.2.1⟩)]
        have h1 := hleft S x y (z x) hS.1 hS.2.1 hS.2.2
        have e : (r y (z x) - r x (z x)) ^ 2 = (r x (z x) - r y (z x)) ^ 2 := by ring
        linarith
      · rw [ite_eq_right hS]
        split_ifs
        · linarith [hΦ S x y]
        · norm_num
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound hvxy) h2n.le
    have k2 := mul_le_mul_of_nonneg_left havg hvxy
    nlinarith [k1, k2]
  have hsum : (2 : ℝ) ^ n * ∑ x, ∑ y, v x y * d x y ≤
      (2 : ℝ) ^ n * (18 * ∑ x, ∑ y, v x y * d x (z x)) + 32 * ∑ x, ∑ y, v x y * P x y := by
    calc (2 : ℝ) ^ n * ∑ x, ∑ y, v x y * d x y = ∑ x, ∑ y, (2 : ℝ) ^ n * (v x y * d x y) := by
          simp only [mul_sum]
      _ ≤ ∑ x, ∑ y, ((2 : ℝ) ^ n * (18 * (v x y * d x (z x))) + 32 * (v x y * P x y)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hpoint x y
      _ = _ := by simp only [sum_add_distrib, mul_sum]
  have hA : ∑ x, ∑ y, v x y * d x (z x) ≤ ∑ x, ∑ y, w x y * d x y := by
    calc ∑ x, ∑ y, v x y * d x (z x) = ∑ x, degree v x * d x (z x) := by
          simp only [degree, sum_mul]
      _ ≤ ∑ x, degree w x * d x (z x) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdeg x) (hd x (z x))
      _ = ∑ x, ∑ y, w x y * d x (z x) := by simp only [degree, sum_mul]
      _ ≤ ∑ x, ∑ y, w x y * d x y := sum_le_sum fun x _ => sum_le_sum fun y _ => by
          by_cases hyx : y = x
          · rw [hyx, hw.2.2, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hzmin x y hyx) (hw.2.1 x y)
  have hB : ∑ x, ∑ y, v x y * P x y ≤ (2 : ℝ) ^ n * (4 * ∑ x, ∑ y, w x y * d x y) := by
    have e1 : ∑ x, ∑ y, v x y * P x y =
        ∑ S : Finset (Fin n), ∑ x, ∑ y, restrictWeight v Sᶜ x y * Φ S x y := by
      calc ∑ x, ∑ y, v x y * P x y =
            ∑ x, ∑ y, ∑ S : Finset (Fin n), restrictWeight v Sᶜ x y * Φ S x y := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            rw [hP, mul_sum]
            refine sum_congr rfl fun S _ => ?_
            unfold restrictWeight
            simp only [mem_compl]
            split_ifs <;> simp
        _ = ∑ x, ∑ S : Finset (Fin n), ∑ y, restrictWeight v Sᶜ x y * Φ S x y :=
            sum_congr rfl fun x _ => sum_comm
        _ = _ := sum_comm
    rw [e1]
    calc ∑ S : Finset (Fin n), ∑ x, ∑ y, restrictWeight v Sᶜ x y * Φ S x y ≤
          ∑ S : Finset (Fin n), ∑ x, ∑ y, W S x y * Φ S x y := sum_le_sum fun S _ => henergy S
      _ ≤ ∑ S : Finset (Fin n), 4 * ∑ x, ∑ y, W S x y * d x y := sum_le_sum fun S _ => by
          rw [mul_sum]
          refine sum_le_sum fun x _ => ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ => ?_
          by_cases hxy : x ∈ S ∨ y ∈ S
          · rw [hWS S x y hxy]
            simp
          · have h' := not_or.mp hxy
            have := mul_le_mul_of_nonneg_left (hright S x y h'.1 h'.2) (hW S x y)
            linarith
      _ ≤ ∑ _S : Finset (Fin n), 4 * ∑ x, ∑ y, w x y * d x y := sum_le_sum fun S _ => by
          linarith [hWd S]
      _ = (2 : ℝ) ^ n * (4 * ∑ x, ∑ y, w x y * d x y) := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have h1 := mul_le_mul_of_nonneg_left hA h2n.le
  have h2 : (2 : ℝ) ^ n * ∑ x, ∑ y, v x y * d x y ≤
      (2 : ℝ) ^ n * (146 * ∑ x, ∑ y, w x y * d x y) := by
    nlinarith [hsum, h1, hB]
  exact le_of_mul_le_mul_left h2 h2n

end Comparison

end B0156
