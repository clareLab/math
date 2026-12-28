module

public import B0041.Verify
public import B0041.Basic.Count
public import B0174.Cocycle.Weighted
public import B0174.Cocycle.Tile

@[expose] public section

namespace B0174

open Finset Matrix B0041.Statements Classical

noncomputable section

variable {F : Type} [Field F] {n r : ℕ}

theorem rank_distance_triangle (A B C : Matrix (Fin n) (Fin n) F) :
    ((A - C).rank : ℝ) ≤ (A - B).rank + ((B - C).rank : ℝ) := by
  have h := B0034.rank_add_le (A - B) (B - C)
  rw [sub_add_sub_cancel] at h
  exact_mod_cast h

theorem rank_product_distance (A B C D : Matrix (Fin n) (Fin n) F) :
    ((A * B - C * D).rank : ℝ) ≤ (A - C).rank + ((B - D).rank : ℝ) := by
  refine (rank_distance_triangle _ (C * B) _).trans ?_
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact add_le_add (Nat.cast_le.mpr (rank_mul_le_left _ _))
    (Nat.cast_le.mpr (rank_mul_le_right _ _))

theorem rank_commutator_bound (A B : Fin r → Matrix (Fin n) (Fin n) F)
    {d e : ℝ} (hd : ∀ i j, ((A i * A j - A j * A i).rank : ℝ) ≤ d * n)
    (he : ∀ i, ((A i - B i).rank : ℝ) ≤ e * n) (i j : Fin r) :
    ((B i * B j - B j * B i).rank : ℝ) ≤ (d + 4 * e) * n := by
  have hij := rank_product_distance (A i) (A j) (B i) (B j)
  have hji := rank_product_distance (A j) (A i) (B j) (B i)
  have hrev : (A i * A j - B i * B j).rank = (B i * B j - A i * A j).rank := by
    rw [← B0034.rank_neg, neg_sub]
  rw [hrev] at hij
  linarith [rank_distance_triangle (B i * B j) (A i * A j) (B j * B i),
    rank_distance_triangle (A i * A j) (A j * A i) (B j * B i), he i, he j, hd i j]

theorem weighted_defect_bound (s : Fin r → Equiv.Perm (Fin n)) (w : Fin r → Fin n → Fˣ)
    {d : ℝ} (hd : ∀ i j, ((weightedPerm (s i) (w i) * weightedPerm (s j) (w j) -
      weightedPerm (s j) (w j) * weightedPerm (s i) (w i)).rank : ℝ) ≤ d * n) (i j : Fin r) :
    ((univ.filter fun x => (s i (s j x), w j x * w i (s j x)) ≠
      (s j (s i x), w i x * w j (s i x))).card : ℝ) ≤ 2 * (d * n) := by
  have h := hd i j
  rw [weightedPerm_mul, weightedPerm_mul] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  exact_mod_cast card_weightedPerm_ne_le (s i * s j) (s j * s i)
    (fun x => w j x * w i (s j x)) (fun x => w i x * w j (s i x))

theorem mem_badSet_iff {A : Type} [CommGroup A] (s : Fin r → Equiv.Perm (Fin n))
    (w : Fin r → Fin n → A) (x : Fin n) :
    x ∈ badSet s w ↔ ∃ i j, w i x * w j (s i x) ≠ w j x * w i (s j x) := by
  simp only [badSet, mem_filter, mem_univ, true_and]

theorem weighted_bad_bound (s : Fin r → Equiv.Perm (Fin n)) (w : Fin r → Fin n → Fˣ)
    {d : ℝ} (hd : ∀ i j, ((weightedPerm (s i) (w i) * weightedPerm (s j) (w j) -
      weightedPerm (s j) (w j) * weightedPerm (s i) (w i)).rank : ℝ) ≤ d * n) :
    ((badSet s w).card : ℝ) ≤ 2 * r * r * d * n := by
  let U := fun p : Fin r × Fin r => univ.filter fun x =>
    (s p.1 (s p.2 x), w p.2 x * w p.1 (s p.2 x)) ≠
      (s p.2 (s p.1 x), w p.1 x * w p.2 (s p.1 x))
  have hs : badSet s w ⊆ univ.biUnion U := by
    intro x hx
    obtain ⟨i, j, h⟩ := (mem_badSet_iff s w x).mp hx
    exact mem_biUnion.mpr ⟨(j, i), mem_univ _, mem_filter.mpr
      ⟨mem_univ _, fun he => h (congrArg Prod.snd he)⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (s := univ) (fun (p : Fin r × Fin r) _ =>
    weighted_defect_bound s w hd p.1 p.2))
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem weighted_permutation_bound (s : Fin r → Equiv.Perm (Fin n)) (w : Fin r → Fin n → Fˣ)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ i j, ((weightedPerm (s i) (w i) * weightedPerm (s j) (w j) -
      weightedPerm (s j) (w j) * weightedPerm (s i) (w i)).rank : ℝ) ≤ d * n) :
    (defectCount s : ℝ) ≤ 2 * r * r * d * n := by
  rw [B0041.defectCount_eq_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, 2 * (d * n) := by
      refine sum_le_sum fun i _ => ?_
      rw [Nat.cast_sum]
      refine sum_le_sum fun j _ => ?_
      split_ifs
      · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (weighted_defect_bound s w hd i j)
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hx).2 (congrArg Prod.fst he)⟩
      · simp only [Nat.cast_zero]
        positivity
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem exists_permutation_repair (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ) (s : Fin r → Equiv.Perm (Fin n)),
      (defectCount s : ℝ) ≤ 2 * r * r * d * n →
      ∃ t : Fin r → Equiv.Perm (Fin n), PairwiseCommuting t ∧
        ∀ i, ((univ.filter fun x => s i x ≠ t i x).card : ℝ) ≤ ε * n := by
  by_cases hr2 : 2 ≤ r
  · obtain ⟨C, hC⟩ := B0041.R0094.1 r hr2
    let D : ℝ := ((C : ℝ) + 1) * 2 * r * r
    have hD : 0 < D := by unfold D; positivity
    let d := ε ^ r / D
    refine ⟨d, by unfold d; positivity, ?_⟩
    intro n s hs
    obtain ⟨t, ht, h⟩ := hC n s
    refine ⟨t, ht, fun i => ?_⟩
    have hpow : (changeCount s t : ℝ) ^ r ≤ (ε * n) ^ r := by
      calc
        _ ≤ (C : ℝ) * n ^ (r - 1) * defectCount s := by exact_mod_cast h
        _ ≤ ((C : ℝ) + 1) * n ^ (r - 1) * (2 * r * r * d * n) := by gcongr; linarith
        _ = D * d * ((n : ℝ) ^ (r - 1) * n) := by unfold D; ring
        _ = _ := by
          rw [← pow_succ, Nat.sub_add_cancel hr, mul_pow, show D * d = ε ^ r from
            mul_div_cancel₀ _ hD.ne']
    have hle : (changeCount s t : ℝ) ≤ ε * n :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
    apply le_trans _ hle
    rw [B0041.changeCount_eq_sum]
    exact Nat.cast_le.mpr (single_le_sum
      (f := fun j => (univ.filter fun x => s j x ≠ t j x).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  · have hr1 : r = 1 := by omega
    subst r
    refine ⟨1, one_pos, fun n s _ => ⟨s, fun i j => by rw [Subsingleton.elim i j], fun i => ?_⟩⟩
    simp [mul_nonneg hε.le (Nat.cast_nonneg n)]

end

end B0174
