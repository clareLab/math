module

public import B0061.Configuration.Kronecker
public import B0034.Basic.Monomial

@[expose] public section

namespace B0061

open Finset Matrix B0034.Statements

private theorem rank_cols_mono {G n K : Type*} [Fintype G] [Fintype n] [Field K]
    (M : Matrix G n K) {Y Y' : Finset n} (h : Y ⊆ Y') :
    (M.submatrix id ((↑) : ↥Y → n)).rank ≤ (M.submatrix id ((↑) : ↥Y' → n)).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j, h j.2⟩, rfl⟩

theorem bern_rank_cols_ge {G : Type*} [Fintype G] [DecidableEq G] {K : Type*} [Field K]
    [DecidableEq K] {d : ℕ} (M : Matrix G (Fin d) K)
    (hM : M.rank = Fintype.card G) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * Fintype.card G + s * (1 - s) ^ (d - 1) *
        (((univ.filter fun i => M.col i ≠ 0).card : ℝ) - Fintype.card G) ≤
      bern s univ (fun Y : Finset (Fin d) => ((M.submatrix id ((↑) : ↥Y → Fin d)).rank : ℝ)) := by
  obtain ⟨β, -, hβ1, hβ2⟩ := B0034.exists_cols_indep M univ
  have hrank_univ : (M.submatrix id ((↑) : ↥(univ : Finset (Fin d)) → Fin d)).rank = M.rank := by
    have e : M.submatrix id ((↑) : ↥(univ : Finset (Fin d)) → Fin d) =
        M.submatrix (Equiv.refl G) (Equiv.subtypeUnivEquiv Finset.mem_univ) := rfl
    rw [e, Matrix.rank_submatrix]
  rw [hrank_univ, hM] at hβ1
  have hli : LinearIndependent K (M.submatrix id ((↑) : ↥β → Fin d)).col := by
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    rw [Fintype.card_coe, ← hβ2]
    exact Matrix.rank_eq_finrank_span_cols _
  have hsub : ∀ Y : Finset (Fin d),
      (M.submatrix id ((↑) : ↥(Y ∩ β) → Fin d)).rank = (Y ∩ β).card := by
    intro Y
    have hli' : LinearIndependent K (M.submatrix id ((↑) : ↥(Y ∩ β) → Fin d)).col :=
      hli.comp (fun j : ↥(Y ∩ β) => (⟨j.1, (Finset.mem_inter.mp j.2).2⟩ : ↥β))
        fun a b h => Subtype.ext (congrArg (Subtype.val : ↥β → Fin d) h)
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli', Fintype.card_coe]
  have hβF : β ⊆ univ.filter fun i => M.col i ≠ 0 := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hli.ne_zero (⟨j, hj⟩ : ↥β)⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin d), N = (univ.filter fun i => M.col i ≠ 0) \ β :=
    ⟨_, rfl⟩
  have hNmem : ∀ i ∈ N, i ∈ (univ.filter fun i => M.col i ≠ 0) \ β := fun i hi => hN ▸ hi
  have hNβ : ∀ i ∈ N, i ∉ β := fun i hi => (Finset.mem_sdiff.mp (hNmem i hi)).2
  have hNcol : ∀ i ∈ N, M.col i ≠ 0 := fun i hi =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hNmem i hi)).1).2
  have hNcard : (N.card : ℝ) =
      ((univ.filter fun i => M.col i ≠ 0).card : ℝ) - Fintype.card G := by
    rw [hN, Finset.card_sdiff_of_subset hβF, Nat.cast_sub (Finset.card_le_card hβF), hβ1]
  have hpt : ∀ Y : Finset (Fin d),
      ((Y ∩ β).card : ℝ) + ∑ i ∈ N, (if Y = {i} then (1 : ℝ) else 0) ≤
        ((M.submatrix id ((↑) : ↥Y → Fin d)).rank : ℝ) := by
    intro Y
    by_cases hY : ∃ i ∈ N, Y = {i}
    · obtain ⟨i₀, hi₀, rfl⟩ := hY
      have hsum : ∑ i ∈ N, (if ({i₀} : Finset (Fin d)) = {i} then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀
          (fun i _ hi => ite_eq_right fun h : ({i₀} : Finset (Fin d)) = {i} =>
            hi (Finset.singleton_inj.mp h).symm)
          (fun h => absurd hi₀ h), ite_eq_left rfl]
      have hint : ({i₀} ∩ β : Finset (Fin d)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun a ha => by
          rw [Finset.mem_inter, Finset.mem_singleton] at ha
          exact hNβ i₀ hi₀ (ha.1 ▸ ha.2))
      rw [hsum, hint, Nat.cast_zero, zero_add, Nat.one_le_cast, Nat.one_le_iff_ne_zero, ne_eq,
        Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero]
      intro h0
      have hmem : M.col i₀ ∈ Submodule.span K
          (Set.range (M.submatrix id ((↑) : ↥({i₀} : Finset (Fin d)) → Fin d)).col) :=
        Submodule.subset_span ⟨⟨i₀, Finset.mem_singleton_self i₀⟩, rfl⟩
      rw [h0, Submodule.mem_bot] at hmem
      exact hNcol i₀ hi₀ hmem
    · have hsum : ∑ i ∈ N, (if Y = {i} then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => ite_eq_right fun h : Y = {i} => hY ⟨i, hi, h⟩
      rw [hsum, add_zero, ← hsub Y]
      exact_mod_cast rank_cols_mono M Finset.inter_subset_left
  have havg : bern s univ (fun Y : Finset (Fin d) =>
      ((Y ∩ β).card : ℝ) + ∑ i ∈ N, (if Y = {i} then (1 : ℝ) else 0)) =
      s * Fintype.card G + s * (1 - s) ^ (d - 1) * (N.card : ℝ) := by
    rw [bern_add, bern_sum, bern_inter (Finset.subset_univ β) s (fun Y => (Y.card : ℝ)),
      bern_card, hβ1, Finset.sum_congr rfl fun i _ => bern_eq_singleton (Finset.mem_univ i) s,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  rw [← hNcard, ← havg]
  exact bern_mono hs0 hs1 fun Y _ => hpt Y

theorem isMonomial_inv {K : Type*} [Field K] {n : ℕ} {P : Matrix (Fin n) (Fin n) K}
    (hP : IsMonomial P) : IsMonomial P⁻¹ := by
  obtain ⟨σ, w, hw, hPw⟩ := B0034.exists_perm_of_isMonomial hP
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin n) (Fin n) K,
      Q = Matrix.of fun j k => if k = σ.symm j then (w k)⁻¹ else 0 := ⟨_, rfl⟩
  have hPQ : P * Q = 1 := by
    ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · rw [hPw, ite_eq_left rfl, hQ, Matrix.of_apply, Matrix.one_apply, Equiv.symm_apply_apply]
      by_cases h : k = i
      · rw [h, ite_eq_left rfl, ite_eq_left rfl, mul_inv_cancel₀ (hw i)]
      · rw [ite_eq_right h, ite_eq_right fun h' : i = k => h h'.symm, mul_zero]
    · intro j _ hj
      rw [hPw, ite_eq_right hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Matrix.inv_eq_right_inv hPQ]
  refine B0034.isMonomial_of_perm σ.symm (fun j => (w (σ.symm j))⁻¹)
    (fun j => inv_ne_zero (hw _)) Q fun j k => ?_
  rw [hQ, Matrix.of_apply]
  by_cases h : k = σ.symm j
  · rw [ite_eq_left h, ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem not_monomial_inv {K : Type*} [Field K] {d : ℕ} {A : Matrix (Fin d) (Fin d) K}
    (hA : IsUnit A) (hA' : ¬ IsMonomial A) :
    (∀ i, ∃ j, A⁻¹ j i ≠ 0) ∧ ∃ i j j', j ≠ j' ∧ A⁻¹ j i ≠ 0 ∧ A⁻¹ j' i ≠ 0 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hcol : ∀ i, ∃ j, A⁻¹ j i ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    have h1 : (A * A⁻¹) i i = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero]
    rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_apply_eq] at h1
    exact one_ne_zero h1
  have hrow : ∀ j, ∃ i, A⁻¹ j i ≠ 0 := by
    intro j
    by_contra h
    push Not at h
    have h1 : (A⁻¹ * A) j j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]
    rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_apply_eq] at h1
    exact one_ne_zero h1
  refine ⟨hcol, ?_⟩
  by_contra h
  push Not at h
  apply hA'
  choose τ hτ using hcol
  have hτu : ∀ i j, A⁻¹ j i ≠ 0 → j = τ i := fun i j hj => by
    by_contra hne
    exact hτ i (h i j (τ i) hne hj)
  have hτsurj : Function.Surjective τ := fun j => by
    obtain ⟨i, hi⟩ := hrow j
    exact ⟨i, (hτu i j hi).symm⟩
  have hτinj : Function.Injective τ := Finite.injective_iff_surjective.mpr hτsurj
  have hinv : IsMonomial A⁻¹ := by
    refine ⟨fun j => ?_, fun i => ⟨τ i, hτ i, fun j hj => hτu i j hj⟩⟩
    obtain ⟨i, hi⟩ := hrow j
    refine ⟨i, hi, fun i' hi' => ?_⟩
    exact hτinj ((hτu i' j hi').symm.trans (hτu i j hi))
  have h2 := isMonomial_inv hinv
  rwa [Matrix.nonsing_inv_nonsing_inv A hdet] at h2

theorem sum_one_sub_pow_ge {ι : Type*} [Fintype ι] {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h : ι → ℕ) (h1 : ∀ i, 1 ≤ h i) (h2 : ∃ i, 2 ≤ h i) :
    z * (1 - z) ≤ ∑ i, (1 - (1 - z) ^ h i) - Fintype.card ι * z := by
  classical
  obtain ⟨i₀, hi₀⟩ := h2
  have ha0 : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have ha1 : 1 - z ≤ 1 := by linarith
  have hterm : ∀ i, z ≤ 1 - (1 - z) ^ h i := fun i => by
    have := pow_le_of_le_one ha0 ha1 (Nat.one_le_iff_ne_zero.mp (h1 i))
    linarith
  have hi0 : z + z * (1 - z) ≤ 1 - (1 - z) ^ h i₀ := by
    have := pow_le_pow_of_le_one ha0 ha1 hi₀
    nlinarith [this]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest : ((univ.erase i₀).card : ℝ) * z ≤ ∑ i ∈ univ.erase i₀, (1 - (1 - z) ^ h i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hcard : ((univ.erase i₀).card : ℝ) = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i₀⟩), Nat.cast_one]
  rw [hcard] at hrest
  nlinarith [hrest, hi0]

end B0061
