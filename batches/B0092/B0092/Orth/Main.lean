module

public import B0092.Orth.Rows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements Real

theorem isMonomial_of_perm_zero {R : Type*} [Zero R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (w : Fin n → R) (hw : ∀ i, w i ≠ 0) (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i j, P i j = if j = σ i then w i else 0) : IsMonomial P := by
  constructor
  · intro i
    refine ⟨σ i, ?_, fun j hj => ?_⟩
    · show P i (σ i) ≠ 0
      rw [hP, ite_eq_left rfl]
      exact hw i
    · change P i j ≠ 0 at hj
      by_contra hne
      rw [hP, ite_eq_right hne] at hj
      exact hj rfl
  · intro j
    refine ⟨σ.symm j, ?_, fun i hi => ?_⟩
    · show P (σ.symm j) j ≠ 0
      rw [hP, ite_eq_left (σ.apply_symm_apply j).symm]
      exact hw _
    · change P i j ≠ 0 at hi
      by_contra hne
      have h : ¬ j = σ i := fun h => hne (by rw [h, Equiv.symm_apply_apply])
      rw [hP, ite_eq_right h] at hi
      exact hi rfl

theorem nine_div_sixteen_le_sq (a : ℝ) (m : ℤ) (hm : m = 1 ∨ m = -1)
    (h : (a - m) ^ 2 ≤ 1 / 16) : 9 / 16 ≤ a ^ 2 := by
  have h1 : |a - m| ≤ 1 / 4 := by
    have h2 : (a - m) ^ 2 ≤ (1 / 4) ^ 2 := h.trans_eq (by norm_num)
    have := sq_le_sq.mp h2
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
  have hm1 : |(m : ℝ)| = 1 := by
    rcases hm with rfl | rfl <;> simp
  have h2 : 3 / 4 ≤ |a| := by
    have := abs_sub_abs_le_abs_sub (m : ℝ) a
    rw [abs_sub_comm] at this
    linarith
  calc (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
    _ ≤ |a| ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    _ = a ^ 2 := sq_abs a

theorem hsNorm_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    hsNorm X ^ 2 = (∑ i, ∑ j, X i j ^ 2) / n := by
  rw [hsNorm, Real.sq_sqrt]
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem orthogonal_near_signed_perm : Statements.OrthogonalNearSignedPerm := by
  intro n A hn hA
  classical
  set B := A.map ((↑) : ℚ → ℝ) with hB
  have hBo : Bᵀ * B = 1 := transpose_mul_self_map_of_mem hA
  have hBo' : B * Bᵀ = 1 := mul_eq_one_comm.mp hBo
  have hrow1 : ∀ i, ∑ j, B i j ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hBo' i) i
    simpa [Matrix.mul_apply, sq] using this
  have hcol1 : ∀ j, ∑ i, B i j ^ 2 = 1 := by
    intro j
    have := congrFun (congrFun hBo j) j
    simpa [Matrix.mul_apply, sq] using this
  have hfi := latticePreimage_finiteIndex A
  have hι : 1 ≤ (latticePreimage A).index :=
    Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  set lam := Real.log ((latticePreimage A).index : ℝ) with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by exact_mod_cast hι)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set η := (lam / (2 * n)) ^ ((1 : ℝ) / 4) with hη
  have hη0 : 0 ≤ η := Real.rpow_nonneg (by positivity) _
  have hη4 : η ^ 4 = lam / (2 * n) := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hdiff : ∀ P : Matrix (Fin n) (Fin n) ℤ,
      hsNorm (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) ^ 2 =
        (∑ i, ∑ j, (B i j - P i j) ^ 2) / n := by
    intro P
    rw [hsNorm_sq]
    rfl
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  by_cases hbig : 1 / (32 * π ^ 2) < η
  · refine ⟨1, isMonomial_of_perm_zero 1 (fun _ => 1) (fun _ => one_ne_zero) _ fun i j => ?_,
      fun i j => ?_, ?_⟩
    · rw [Matrix.one_apply, Equiv.Perm.one_apply]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    · rw [Matrix.one_apply]
      split_ifs <;> simp
    · rw [hdiff]
      have hle : ∀ i j, (B i j - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)) ^ 2 ≤
          2 * B i j ^ 2 + 2 * ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) ^ 2 := fun i j => by
        nlinarith [sq_nonneg (B i j + ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ))]
      have hone : ∀ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) ^ 2 = 1 := by
        intro i
        rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
          fun h => absurd (mem_univ i) h]
        simp
      have hsum : ∑ i, ∑ j, (B i j - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)) ^ 2 ≤ 4 * n := by
        calc _ ≤ ∑ i, ∑ j, (2 * B i j ^ 2 +
              2 * ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) ^ 2) :=
              sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j
          _ = ∑ i, (4 : ℝ) := by
              refine sum_congr rfl fun i _ => ?_
              rw [sum_add_distrib, ← mul_sum, ← mul_sum, hrow1, hone]
              norm_num
          _ = 4 * n := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have h4 : 4 < 128 * π ^ 2 * η := by
        have h5 : 1 < 32 * π ^ 2 * η := by
          rw [div_lt_iff₀ (by positivity)] at hbig
          linarith
        linarith
      rw [div_le_iff₀ hn']
      nlinarith
  · rw [not_lt] at hbig
    have hsmall : 2 * π ^ 2 * η ≤ 1 / 16 := by
      rw [le_div_iff₀ (by positivity)] at hbig
      linarith
    obtain ⟨y, ξ, hint, hsum⟩ := exists_class_errors A hA hn
    have hsqrt : Real.sqrt (n * lam / 2) = n * η ^ 2 := by
      have e : n * lam / 2 = (n * η ^ 2) ^ 2 := by
        have : lam = 2 * n * η ^ 4 := by
          rw [hη4]
          field_simp
        rw [this]
        ring
      rw [e, Real.sqrt_sq (by positivity)]
    rw [hsqrt] at hsum
    set G := univ.filter fun i => ∑ x, ξ x i ^ 2 ≤ η * 2 ^ n with hG
    have hψ : ∀ i ∈ G, ∑ j, (B i j - round (B i j)) ^ 2 ≤ 2 * π ^ 2 * η := by
      intro i hi
      rw [hG, mem_filter] at hi
      exact sum_sq_sub_round_le (fun j => B i j) (y i) (fun x => ξ x i) (fun x => hint x i)
        hη0 hsmall hi.2
    have hj : ∀ i, ∃ j₀, i ∈ G → (round (B i j₀) = 1 ∨ round (B i j₀) = -1) ∧
        ∀ j, j ≠ j₀ → round (B i j) = 0 := by
      intro i
      by_cases hi : i ∈ G
      · obtain ⟨j₀, h1, h2⟩ :=
          exists_signed_entry (fun j => B i j) (hrow1 i) ((hψ i hi).trans hsmall)
        exact ⟨j₀, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨i, fun h => absurd h hi⟩
    choose jf hjf using hj
    have hbigentry : ∀ i ∈ G, 9 / 16 ≤ B i (jf i) ^ 2 := by
      intro i hi
      refine nine_div_sixteen_le_sq _ _ (hjf i hi).1 ?_
      have := single_le_sum (f := fun j => (B i j - round (B i j)) ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ (jf i))
      exact this.trans ((hψ i hi).trans hsmall)
    have hinj : ∀ i ∈ G, ∀ i' ∈ G, jf i = jf i' → i = i' := by
      intro i hi i' hi' heq
      by_contra hne
      have h1 := hbigentry i hi
      have h2 := hbigentry i' hi'
      rw [← heq] at h2
      have h3 : ∑ i'' ∈ {i, i'}, B i'' (jf i) ^ 2 ≤ ∑ i'', B i'' (jf i) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      rw [sum_pair hne, hcol1] at h3
      linarith
    let e : {i // i ∈ G} ≃ {j // j ∈ G.image jf} :=
      Equiv.ofBijective (fun i => ⟨jf i, mem_image_of_mem jf i.2⟩)
        ⟨fun i i' h => Subtype.ext (hinj i i.2 i' i'.2 (congrArg Subtype.val h)), fun j => by
          obtain ⟨i, hi, hij⟩ := mem_image.mp j.2
          exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩
    set σ := e.extendSubtype with hσ
    have hσG : ∀ i ∈ G, σ i = jf i := fun i hi => by
      rw [hσ, Equiv.extendSubtype_apply_of_mem e i hi]
      rfl
    set w : Fin n → ℤ := fun i => if i ∈ G then round (B i (σ i)) else 1 with hw
    have hw0 : ∀ i, w i ≠ 0 := by
      intro i
      simp only [hw]
      split_ifs with hi
      · rw [hσG i hi]
        rcases (hjf i hi).1 with h | h <;> rw [h] <;> norm_num
      · exact one_ne_zero
    have hw1 : ∀ i, w i = 1 ∨ w i = -1 := by
      intro i
      simp only [hw]
      split_ifs with hi
      · rw [hσG i hi]
        exact (hjf i hi).1
      · exact Or.inl rfl
    set P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if j = σ i then w i else 0 with hP
    have hPapply : ∀ i j, P i j = if j = σ i then w i else 0 := fun _ _ => rfl
    refine ⟨P, isMonomial_of_perm_zero σ w hw0 P hPapply, fun i j => ?_, ?_⟩
    · rw [hPapply]
      split_ifs
      · rcases hw1 i with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
    rw [hdiff]
    have hgood : ∀ i ∈ G, ∑ j, (B i j - P i j) ^ 2 = ∑ j, (B i j - round (B i j)) ^ 2 := by
      intro i hi
      refine sum_congr rfl fun j _ => ?_
      rw [hPapply]
      by_cases hj : j = σ i
      · rw [ite_eq_left hj]
        simp only [hw, hi, ↓reduceIte]
        rw [hj]
      · rw [ite_eq_right hj, (hjf i hi).2 j (by rw [← hσG i hi]; exact hj)]
    have hbad : ∀ i, i ∉ G → ∑ j, (B i j - P i j) ^ 2 ≤ 4 := by
      intro i hi
      have hP1 : ∑ j, ((P i j : ℤ) : ℝ) ^ 2 = 1 := by
        rw [sum_eq_single (σ i) (fun j _ hj => by rw [hPapply, ite_eq_right hj]; simp)
          fun h => absurd (mem_univ _) h]
        rw [hPapply, ite_eq_left rfl]
        rcases hw1 i with h | h <;> rw [h] <;> norm_num
      have hle : ∀ j, (B i j - P i j) ^ 2 ≤ 2 * B i j ^ 2 + 2 * ((P i j : ℤ) : ℝ) ^ 2 :=
        fun j => by nlinarith [sq_nonneg (B i j + (P i j : ℝ))]
      calc ∑ j, (B i j - P i j) ^ 2 ≤ ∑ j, (2 * B i j ^ 2 + 2 * ((P i j : ℤ) : ℝ) ^ 2) :=
            sum_le_sum fun j _ => hle j
        _ = 4 := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, hrow1, hP1]
            norm_num
    have hbadcard : ((univ.filter fun i => i ∉ G).card : ℝ) ≤ n * η := by
      have htot : ∑ i, ∑ x, ξ x i ^ 2 ≤ 2 ^ n * (n * η ^ 2) := by
        rw [sum_comm]
        exact hsum
      have hsub : ∑ i ∈ univ.filter (fun i => i ∉ G), ∑ x, ξ x i ^ 2 ≤ ∑ i, ∑ x, ξ x i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
          sum_nonneg fun x _ => sq_nonneg _
      have hlt : ∀ i ∈ univ.filter (fun i => i ∉ G), η * 2 ^ n < ∑ x, ξ x i ^ 2 := by
        intro i hi
        rw [mem_filter] at hi
        have := hi.2
        rw [hG, mem_filter, not_and] at this
        exact lt_of_not_ge (this (mem_univ i))
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      rcases eq_or_lt_of_le hη0 with h0 | hpos
      · have hempty : univ.filter (fun i => i ∉ G) = ∅ := by
          by_contra hne
          obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
          have h1 := sum_pos (fun i hi => (lt_of_le_of_lt (by rw [← h0]; simp) (hlt i hi)))
            ⟨i, hi⟩
          rw [← h0] at htot
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at htot
          linarith
        rw [hempty, card_empty, Nat.cast_zero]
        positivity
      · have h1 : ((univ.filter fun i => i ∉ G).card : ℝ) * (η * 2 ^ n) ≤
            ∑ i ∈ univ.filter (fun i => i ∉ G), ∑ x, ξ x i ^ 2 := by
          calc _ = ∑ i ∈ univ.filter (fun i => i ∉ G), η * 2 ^ n := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := sum_le_sum fun i hi => (hlt i hi).le
        have h3 : ((univ.filter fun i => i ∉ G).card : ℝ) * (η * 2 ^ n) ≤
            (n * η) * (η * 2 ^ n) := by
          have : (n * η) * (η * 2 ^ n) = 2 ^ n * (n * η ^ 2) := by ring
          rw [this]
          linarith
        exact le_of_mul_le_mul_right h3 (by positivity)
    have hsplit := sum_filter_add_sum_filter_not univ (fun i => i ∈ G)
      (fun i => ∑ j, (B i j - (P i j : ℝ)) ^ 2)
    have hG1 : ∑ i ∈ univ.filter (fun i => i ∈ G), ∑ j, (B i j - (P i j : ℝ)) ^ 2 ≤
        n * (2 * π ^ 2 * η) := by
      calc _ ≤ ∑ i ∈ univ.filter (fun i => i ∈ G), 2 * π ^ 2 * η :=
            sum_le_sum fun i hi => by
              rw [mem_filter] at hi
              rw [hgood i hi.2]
              exact hψ i hi.2
        _ = (univ.filter fun i => i ∈ G).card * (2 * π ^ 2 * η) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ n * (2 * π ^ 2 * η) := by
            have : ((univ.filter fun i => i ∈ G).card : ℝ) ≤ n := by
              have := card_le_univ (univ.filter fun i => i ∈ G)
              rw [Fintype.card_fin] at this
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right this (by positivity)
    have hG2 : ∑ i ∈ univ.filter (fun i => i ∉ G), ∑ j, (B i j - (P i j : ℝ)) ^ 2 ≤
        4 * (n * η) := by
      calc _ ≤ ∑ i ∈ univ.filter (fun i => i ∉ G), (4 : ℝ) :=
            sum_le_sum fun i hi => by
              rw [mem_filter] at hi
              exact hbad i hi.2
        _ = (univ.filter fun i => i ∉ G).card * 4 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (n * η) * 4 := mul_le_mul_of_nonneg_right hbadcard (by norm_num)
        _ = 4 * (n * η) := by ring
    rw [div_le_iff₀ hn']
    have hpi2 : (1 : ℝ) ≤ π ^ 2 := by nlinarith
    have hfin : n * (2 * π ^ 2 * η) + 4 * (n * η) ≤ 128 * π ^ 2 * η * n := by
      have := mul_nonneg hn'.le hη0
      nlinarith
    linarith

end B0092
