module

public import B0061.KroneckerPower
public import B0061.Bernoulli.Uniform

@[expose] public section

namespace B0061

open Finset Matrix Filter Topology B0034.Statements B0061.Statements
open scoped Kronecker

section Perm

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem cfgRank_of_perm (π : Equiv.Perm ι) (c : ι → K) (hc : ∀ x, c x ≠ 0)
    {C : Matrix ι ι K} (hC : ∀ x y, C x y = if y = π x then c x else 0) (S T : Finset ι) :
    cfgRank C S T = (S ∪ T.map π.symm.toEmbedding).card := by
  have hcol : ∀ y, C.col y = c (π.symm y) • (Pi.single (π.symm y) 1 : ι → K) := fun y => by
    ext x
    rw [show C.col y x = C x y from rfl, hC, Pi.smul_apply, smul_eq_mul]
    by_cases h : x = π.symm y
    · subst h
      rw [Equiv.apply_symm_apply, ite_eq_left rfl, Pi.single_eq_same, mul_one]
    · rw [ite_eq_right fun h' => h (by rw [h', Equiv.symm_apply_apply]),
        Pi.single_eq_of_ne h, mul_zero]
  have hspan : Submodule.span K (cfgVec C '' ↑(S.disjSum T)) =
      Submodule.span K (cfgVec C '' ↑((S ∪ T.map π.symm.toEmbedding).disjSum (∅ : Finset ι))) := by
    rw [image_cfgVec, image_cfgVec, Finset.coe_empty, Set.image_empty, Set.union_empty]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact Submodule.subset_span
          ⟨x, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx)), rfl⟩
      · rw [hcol]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨π.symm y, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_map_equiv.mpr ?_)), rfl⟩)
        rw [Equiv.symm_symm, Equiv.apply_symm_apply]
        exact Finset.mem_coe.mp hy
    · rw [Submodule.span_le]
      rintro v ⟨x, hx, rfl⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
      · exact Submodule.subset_span (Set.mem_union_left _ ⟨x, Finset.mem_coe.mpr hx, rfl⟩)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        have e : (Pi.single (π.symm.toEmbedding y) 1 : ι → K) =
            (c (π.symm y))⁻¹ • C.col y := by
          rw [hcol, smul_smul, inv_mul_cancel₀ (hc _), one_smul, Equiv.coe_toEmbedding]
        show (Pi.single (π.symm.toEmbedding y) 1 : ι → K) ∈ _
        rw [e]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_union_right _ ⟨y, Finset.mem_coe.mpr hy, rfl⟩))
  have h : cfgRank C S T = cfgRank C (S ∪ T.map π.symm.toEmbedding) ∅ := by
    unfold cfgRank
    rw [hspan]
  rw [h, cfgRank_empty_right]

theorem bern_expRank_of_perm (π : Equiv.Perm ι) (c : ι → K) (hc : ∀ x, c x ≠ 0)
    {C : Matrix ι ι K} (hC : ∀ x y, C x y = if y = π x then c x else 0) (s t : ℝ) :
    bern s univ (expRank C t) = (s + t - s * t) * Fintype.card ι := by
  have h : ∀ S, expRank C t S = bern t univ (fun U => ((S ∪ U).card : ℝ)) := fun S => by
    unfold expRank
    rw [bern_finsetCongr π.symm t (fun U => ((S ∪ U).card : ℝ))]
    exact bern_congr fun T _ => by rw [cfgRank_of_perm π c hc hC]
  rw [bern_congr fun S _ => h S]
  refine (bern_union s t univ (fun U => (U.card : ℝ))).trans ?_
  rw [bern_card, Finset.card_univ]

end Perm

section Avg

variable {n : ℕ}

theorem bernoulliAvg_mono {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {φ ψ : Finset (Fin n) → Finset (Fin n) → ℝ} (h : ∀ I J, φ I J ≤ ψ I J) :
    bernoulliAvg a b φ ≤ bernoulliAvg a b ψ := by
  rw [bernoulliAvg_eq_bern, bernoulliAvg_eq_bern]
  exact bern_mono ha0 ha1 fun I _ => bern_mono hb0 hb1 fun J _ => h I J

theorem uniformAvg_le_of_le {p q : ℕ} {φ ψ : Finset (Fin n) → Finset (Fin n) → ℝ}
    (h : ∀ I ∈ powersetCard p (univ : Finset (Fin n)), ∀ J ∈ powersetCard q (univ : Finset (Fin n)),
      φ I J ≤ ψ I J) : uniformAvg p q φ ≤ uniformAvg p q ψ := by
  unfold uniformAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun I hI => Finset.sum_le_sum fun J hJ =>
    h I hI J hJ) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem uniformAvg_affine {p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) (c₁ c₂ : ℝ)
    (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg p q (fun I J => c₁ + c₂ * φ I J) = c₁ + c₂ * uniformAvg p q φ := by
  have hc : (n.choose p : ℝ) * n.choose q ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hp).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hq).ne')
  apply mul_left_cancel₀ hc
  have h2 := uniformAvg_mul_choose hp hq φ
  rw [uniformAvg_mul_choose hp hq, mul_add, mul_left_comm _ c₂, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem uniformAvg_const {p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) (c : ℝ) :
    uniformAvg p q (fun _ _ : Finset (Fin n) => c) = c := by
  simpa using uniformAvg_affine hp hq c 0 (fun _ _ => 0)

end Avg

section Kron

variable {K : Type*} [Field K] {d : ℕ}

theorem two_le_of_not_isMonomial {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) : 2 ≤ d := by
  obtain ⟨-, i, j, j', hjj', -, -⟩ := not_monomial_inv hA hA'
  have h1 := j.2
  have h2 := j'.2
  have h3 : (j : ℕ) ≠ j' := fun h => hjj' (Fin.ext h)
  omega

theorem kronPow_eq (A : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    kronPow A k = (wordKron A k).submatrix finFunctionFinEquiv.symm finFunctionFinEquiv.symm := by
  ext x y
  rfl

theorem kronNormRank_eq_normExpRank (A : Matrix (Fin d) (Fin d) K) (k : ℕ) (s t : ℝ) :
    kronNormRank A k s t = normExpRank (kronPow A k) s t := by
  show normExpRank (wordKron A k) s t = _
  rw [kronPow_eq, normExpRank_submatrix]

theorem subRank_add_card_compl {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    subRank B I J + Iᶜ.card = cfgRank B Iᶜ J := by
  rw [cfgRank_eq, add_comm]
  congr 1
  unfold subRank
  rw [compl_compl]

theorem subRank_le_card_left {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    subRank B I J ≤ I.card := by
  unfold subRank
  exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe I)

theorem subRank_le_card_right {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    subRank B I J ≤ J.card := by
  unfold subRank
  exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe J)

theorem subRank_le {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    subRank B I J ≤ n :=
  (subRank_le_card_left B I J).trans ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n))

theorem subRank_mono {n : ℕ} (B : Matrix (Fin n) (Fin n) K) {I I' J J' : Finset (Fin n)}
    (hI : I ⊆ I') (hJ : J ⊆ J') : subRank B I J ≤ subRank B I' J' := by
  unfold subRank
  exact Matrix.rank_submatrix_le (B.submatrix ((↑) : I' → Fin n) ((↑) : J' → Fin n))
    (fun i : I => (⟨i, hI i.2⟩ : I')) (fun j : J => (⟨j, hJ j.2⟩ : J'))

theorem bernoulliAvg_subRank {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (a b : ℝ) :
    bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) =
      bern (1 - a) univ (expRank B b) - (1 - a) * n := by
  have h1 : ∀ I : Finset (Fin n), bern b univ (fun J => (subRank B I J : ℝ)) =
      expRank B b Iᶜ - (Iᶜ.card : ℝ) := fun I => by
    have e : ∀ J, (subRank B I J : ℝ) = (cfgRank B Iᶜ J : ℝ) - (Iᶜ.card : ℝ) := fun J => by
      rw [← subRank_add_card_compl, Nat.cast_add, add_sub_cancel_right]
    unfold expRank
    rw [bern_congr fun J _ => e J, bern_sub, bern_const]
  rw [bernoulliAvg_eq_bern, bern_congr fun I _ => h1 I, bern_sub, bern_compl a (expRank B b),
    bern_compl a (fun S => (S.card : ℝ)), bern_card, Finset.card_univ, Fintype.card_fin]

theorem bernoulliAvg_subRank_div (A : Matrix (Fin d) (Fin d) K) (hd : 0 < d) (k : ℕ)
    (a b : ℝ) : bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k =
      kronNormRank A k (1 - a) b - (1 - a) := by
  have hN : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hd) k
  rw [bernoulliAvg_subRank, kronNormRank_eq_normExpRank]
  unfold normExpRank
  rw [Fintype.card_fin, Nat.cast_pow, sub_div, mul_div_assoc, div_self hN.ne', mul_one]

theorem min_eq_min_sub (a b : ℝ) : min a b = min ((1 - a) + b) 1 - (1 - a) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith)]
    ring

theorem abs_bernoulliAvg_sub_le {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k -
        min a b| ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := kronNormRank_uniform hA hA' hε
  refine ⟨k₀, fun k hk a b ha0 ha1 hb0 hb1 => ?_⟩
  rw [bernoulliAvg_subRank_div A (pos_of_not_isMonomial hA') k a b, min_eq_min_sub a b,
    sub_sub_sub_cancel_right]
  exact hk₀ k hk (1 - a) b (by linarith) (by linarith) hb0 hb1

theorem kronPow_of_isMonomial {A : Matrix (Fin d) (Fin d) K} (hA : IsMonomial A) (k : ℕ) :
    ∃ (π : Equiv.Perm (Fin (d ^ k))) (c : Fin (d ^ k) → K), (∀ x, c x ≠ 0) ∧
      ∀ x y, kronPow A k x y = if y = π x then c x else 0 := by
  obtain ⟨σ, w, hw, hAw⟩ := B0034.exists_perm_of_isMonomial hA
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (d ^ k)), π =
      (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ : Fin k => σ)).trans
        finFunctionFinEquiv := ⟨_, rfl⟩
  have hπe : ∀ x l, finFunctionFinEquiv.symm (π x) l = σ (finFunctionFinEquiv.symm x l) :=
    fun x l => by
      rw [hπ]
      simp
  refine ⟨π, fun x => ∏ l, w (finFunctionFinEquiv.symm x l),
    fun x => Finset.prod_ne_zero_iff.mpr fun l _ => hw _, fun x y => ?_⟩
  show ∏ l : Fin k, A (finFunctionFinEquiv.symm x l) (finFunctionFinEquiv.symm y l) = _
  by_cases h : y = π x
  · subst h
    rw [ite_eq_left rfl]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hAw, hπe, ite_eq_left rfl]
  · rw [ite_eq_right h]
    obtain ⟨l, hl⟩ : ∃ l, finFunctionFinEquiv.symm y l ≠ σ (finFunctionFinEquiv.symm x l) := by
      by_contra hc
      refine h (finFunctionFinEquiv.symm.injective (funext fun l => ?_))
      rw [hπe]
      by_contra hl
      exact hc ⟨l, hl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hAw, ite_eq_right hl])

theorem monomial_bernoulliAvg {A : Matrix (Fin d) (Fin d) K} (hA : IsMonomial A) (k : ℕ)
    (a b : ℝ) : bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) =
      a * b * (d : ℝ) ^ k := by
  obtain ⟨π, c, hc, hB⟩ := kronPow_of_isMonomial hA k
  rw [bernoulliAvg_subRank, bern_expRank_of_perm π c hc hB, Fintype.card_fin, Nat.cast_pow]
  ring

end Kron

section FullRank

variable {K : Type*} [Field K]

theorem kronPow_upper_row (k : ℕ) {x : Fin (2 ^ k)} (hx : x = finFunctionFinEquiv fun _ => 1)
    (y : Fin (2 ^ k)) (hy : y ≠ x) : kronPow !![(1 : K), 1; 0, 1] k x y = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, finFunctionFinEquiv.symm y l ≠ 1 := by
    by_contra hc
    refine hy (finFunctionFinEquiv.symm.injective (funext fun l => ?_))
    rw [hx, Equiv.symm_apply_apply]
    by_contra hl
    exact hc ⟨l, hl⟩
  show ∏ l' : Fin k, !![(1 : K), 1; 0, 1] (finFunctionFinEquiv.symm x l')
    (finFunctionFinEquiv.symm y l') = 0
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  have h0 : ∀ j : Fin 2, j ≠ 1 → j = 0 := by decide
  rw [hx, Equiv.symm_apply_apply, h0 _ hl]
  simp

theorem fullRank_prob_le (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    bernoulliAvg a b (fun I J =>
      if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (1 : ℝ)
      else 0) ≤ 1 - a * (1 - b) + 2 / ((b - a) ^ 2 * 2 ^ k) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 ^ k), x = finFunctionFinEquiv fun _ => 1 := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((univ : Finset (Fin (2 ^ k))).card : ℝ) := ⟨_, rfl⟩
  have hN : N = 2 ^ k := by
    rw [hNdef, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hNpos : 0 < N := by
    rw [hN]
    positivity
  have hab' : 0 < b - a := sub_pos.mpr hab
  have hba : 0 < (b - a) * N := mul_pos hab' hNpos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (b - a) * N / 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    linarith
  have hpt : ∀ I J : Finset (Fin (2 ^ k)),
      (if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (1 : ℝ)
        else 0) ≤
        1 - (if x ∈ I then 1 else 0) * (1 - if x ∈ J then 1 else 0) +
          (if c ≤ |(I.card : ℝ) - a * N| then 1 else 0) +
          (if c ≤ |(J.card : ℝ) - b * N| then 1 else 0) := by
    intro I J
    have h1 : (0 : ℝ) ≤ 1 - (if x ∈ I then 1 else 0) * (1 - if x ∈ J then 1 else 0) := by
      split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if c ≤ |(I.card : ℝ) - a * N| then 1 else 0 := by
      split_ifs <;> norm_num
    have h3 : (0 : ℝ) ≤ if c ≤ |(J.card : ℝ) - b * N| then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hr : subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card
    · rw [ite_eq_left hr]
      by_cases hxI : x ∈ I
      · by_cases hxJ : x ∈ J
        · rw [ite_eq_left hxI, ite_eq_left hxJ]
          linarith
        · have hrk : subRank (kronPow !![(1 : K), 1; 0, 1] k) I J ≤ I.card - 1 := by
            unfold subRank
            refine (B0034.rank_le_of_zero_rows _ (univ.erase ⟨x, hxI⟩)
              fun i hi j => ?_).trans ?_
            · have hi' : i = ⟨x, hxI⟩ := by
                by_contra hne
                exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
              rw [Matrix.submatrix_apply, hi']
              exact kronPow_upper_row k hx j fun h => hxJ (h ▸ j.2)
            · simp only [Finset.card_erase_of_mem (Finset.mem_univ (⟨x, hxI⟩ : I)),
                Finset.card_univ,
                Fintype.card_coe, le_refl]
          have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨x, hxI⟩
          have hJI : J.card < I.card := by
            rcases le_total I.card J.card with h | h
            · rw [min_eq_left h] at hr
              omega
            · rw [min_eq_right h] at hr
              omega
          have hJI' : (J.card : ℝ) + 1 ≤ I.card := by exact_mod_cast hJI
          by_cases hcase : (a + b) / 2 * N ≤ I.card
          · have hc1 : c ≤ |(I.card : ℝ) - a * N| := by
              rw [abs_of_nonneg (by nlinarith), hc]
              nlinarith
            rw [ite_eq_left hc1]
            linarith
          · have hc1 : c ≤ |(J.card : ℝ) - b * N| := by
              rw [abs_of_nonpos (by nlinarith), hc]
              nlinarith
            rw [ite_eq_left hc1]
            linarith
      · rw [ite_eq_right hxI]
        linarith
    · rw [ite_eq_right hr]
      linarith
  refine (bernoulliAvg_mono ha.le (by linarith) (by linarith) hb.le fun I J => hpt I J).trans ?_
  rw [bernoulliAvg_eq_bern]
  simp only [bern_add, bern_sub, bern_const, bern_const_mul, bern_mul_const,
    bern_mem (Finset.mem_univ x)]
  have hPa := bern_abs_card_sub_ge_le ha.le (by linarith) (univ : Finset (Fin (2 ^ k))) hcpos
  have hPb := bern_abs_card_sub_ge_le (by linarith) hb.le (univ : Finset (Fin (2 ^ k))) hcpos
  rw [← hNdef] at hPa hPb
  have hq : ∀ p : ℝ, p * (1 - p) * N / c ^ 2 ≤ 1 / ((b - a) ^ 2 * N) := fun p => by
    rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hX : 0 ≤ (b - a) ^ 2 * N ^ 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg (p - 1 / 2)) hX]
  have h2 : 2 / ((b - a) ^ 2 * 2 ^ k) = 1 / ((b - a) ^ 2 * N) + 1 / ((b - a) ^ 2 * N) := by
    rw [hN]
    ring
  rw [h2]
  linarith [hq a, hq b]

end FullRank

section Deviation

variable {K : Type*} [Field K] {n : ℕ}

theorem bernoulliAvg_abs_le (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {c : ℝ} (hc : 0 < c) :
    bernoulliAvg a b (fun I J => |(subRank B I J : ℝ) / n - min a b|) ≤
      (min a b - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n) + c +
        1 / (4 * n * c) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt : ∀ I J : Finset (Fin n), |(subRank B I J : ℝ) / n - min a b| ≤
      (min (I.card : ℝ) J.card - subRank B I J) / n + |(I.card : ℝ) / n - a| +
        |(J.card : ℝ) / n - b| := fun I J => by
    have hr : (subRank B I J : ℝ) ≤ min (I.card : ℝ) J.card :=
      le_min (by exact_mod_cast subRank_le_card_left B I J)
        (by exact_mod_cast subRank_le_card_right B I J)
    have hD : 0 ≤ (min (I.card : ℝ) J.card - subRank B I J) / n :=
      div_nonneg (by linarith) hnR.le
    have hm : |min (I.card : ℝ) J.card / n - min a b| ≤
        |(I.card : ℝ) / n - a| + |(J.card : ℝ) / n - b| := by
      rw [← min_div_div_right hnR.le]
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
        (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
    have e : (subRank B I J : ℝ) / n = min (I.card : ℝ) J.card / n -
        (min (I.card : ℝ) J.card - subRank B I J) / n := by ring
    have hm' := abs_le.mp hm
    rw [e, abs_le]
    constructor <;> linarith [hm'.1, hm'.2, abs_nonneg ((I.card : ℝ) / n - a),
      abs_nonneg ((J.card : ℝ) / n - b)]
  refine (bernoulliAvg_mono ha0 ha1 hb0 hb1 hpt).trans ?_
  have hsplit : bernoulliAvg a b (fun I J => (min (I.card : ℝ) J.card - subRank B I J) / n +
      |(I.card : ℝ) / n - a| + |(J.card : ℝ) / n - b|) =
      bernoulliAvg a b (fun I J : Finset (Fin n) => min (I.card : ℝ) J.card) / n -
        bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n +
        bern a univ (fun I : Finset (Fin n) => |(I.card : ℝ) / n - a|) +
        bern b univ (fun J : Finset (Fin n) => |(J.card : ℝ) / n - b|) := by
    rw [bernoulliAvg_eq_bern, bernoulliAvg_eq_bern, bernoulliAvg_eq_bern]
    simp only [bern_add, bern_sub, bern_div_const, bern_const]
    ring
  have hne : (univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hPa := bern_abs_card_div_sub_le ha0 ha1 hne hc
  have hPb := bern_abs_card_div_sub_le hb0 hb1 hne hc
  rw [Finset.card_univ, Fintype.card_fin] at hPa hPb
  have hEa : bernoulliAvg a b (fun I J : Finset (Fin n) => min (I.card : ℝ) J.card) ≤ a * n := by
    rw [bernoulliAvg_eq_bern]
    refine (bern_mono ha0 ha1 fun I _ => bern_mono hb0 hb1 fun J _ =>
      min_le_left (I.card : ℝ) J.card).trans_eq ?_
    rw [bern_congr fun I _ => bern_const b univ (I.card : ℝ), bern_card, Finset.card_univ,
      Fintype.card_fin]
  have hEb : bernoulliAvg a b (fun I J : Finset (Fin n) => min (I.card : ℝ) J.card) ≤ b * n := by
    rw [bernoulliAvg_eq_bern]
    refine (bern_mono ha0 ha1 fun I _ => bern_mono hb0 hb1 fun J _ =>
      min_le_right (I.card : ℝ) J.card).trans_eq ?_
    rw [bern_const, bern_card, Finset.card_univ, Fintype.card_fin]
  have hEm : bernoulliAvg a b (fun I J : Finset (Fin n) => min (I.card : ℝ) J.card) / n ≤
      min a b := by
    rw [div_le_iff₀ hnR]
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact hEa
    · rw [min_eq_right h]
      exact hEb
  have h8 : 1 / (8 * (n : ℝ) * c) = 1 / (4 * n * c) / 2 := by
    rw [div_div, show (4 : ℝ) * n * c * 2 = 8 * n * c by ring]
  rw [hsplit]
  linarith

theorem bern_card_gt_floor_le {a ε : ℝ} (ha1 : a ≤ 1) (hε : 0 < ε) (hn : 0 < n) :
    bern (max (a - ε) 0) univ (fun I : Finset (Fin n) => if ⌊a * n⌋₊ < I.card then 1 else 0) ≤
      1 / (4 * ε ^ 2 * n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases h : a - ε ≤ 0
  · rw [max_eq_right h, bern_zero, Finset.card_empty, ite_eq_right (Nat.not_lt_zero _)]
    positivity
  · have h' : 0 < a - ε := not_le.mp h
    rw [max_eq_left h'.le]
    have hcp : 0 < ε * n := mul_pos hε hnR
    have hpt : ∀ I ⊆ (univ : Finset (Fin n)), (if ⌊a * n⌋₊ < I.card then (1 : ℝ) else 0) ≤
        if ε * n ≤ |(I.card : ℝ) - (a - ε) * ((univ : Finset (Fin n)).card : ℝ)| then 1
        else 0 := fun I _ => by
      by_cases hI : ⌊a * n⌋₊ < I.card
      · have hc1 : ε * n ≤ |(I.card : ℝ) - (a - ε) * ((univ : Finset (Fin n)).card : ℝ)| := by
          rw [Finset.card_univ, Fintype.card_fin]
          have h1 : a * n < ⌊a * n⌋₊ + 1 := Nat.lt_floor_add_one _
          have h2 : ((⌊a * n⌋₊ : ℕ) : ℝ) + 1 ≤ I.card := by exact_mod_cast hI
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith
        simp only [ite_eq_left hI, ite_eq_left hc1, le_refl]
      · rw [ite_eq_right hI]
        split_ifs <;> norm_num
    refine (bern_mono h'.le (by linarith) hpt).trans ?_
    refine (bern_abs_card_sub_ge_le h'.le (by linarith) univ hcp).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
    have hX : 0 ≤ (ε * n) ^ 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg (a - ε - 1 / 2)) hX]

theorem uniformAvg_abs_le (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) {u : ℝ}
    (hu : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      min a b - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n ≤ u)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    uniformAvg ⌊a * n⌋₊ ⌊b * n⌋₊ (fun I J => |(subRank B I J : ℝ) / n - min a b|) ≤
      ε + u + 1 / (2 * ε ^ 2 * n) + 1 / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨p, hp⟩ : ∃ p, p = ⌊a * n⌋₊ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⌊b * n⌋₊ := ⟨_, rfl⟩
  have hpn : p ≤ n := by
    rw [hp]
    exact Nat.floor_le_of_le (by nlinarith)
  have hqn : q ≤ n := by
    rw [hq]
    exact Nat.floor_le_of_le (by nlinarith)
  have hp1 : (p : ℝ) ≤ a * n := by
    rw [hp]
    exact Nat.floor_le (by positivity)
  have hp2 : a * n < p + 1 := by
    rw [hp]
    exact Nat.lt_floor_add_one _
  have hq1 : (q : ℝ) ≤ b * n := by
    rw [hq]
    exact Nat.floor_le (by positivity)
  have hq2 : b * n < q + 1 := by
    rw [hq]
    exact Nat.lt_floor_add_one _
  rw [← hp, ← hq]
  obtain ⟨V, hV⟩ : ∃ V, V = uniformAvg p q (fun I J => (subRank B I J : ℝ)) := ⟨_, rfl⟩
  have hfrac : ∀ (m : ℕ) (x : ℝ), (m : ℝ) ≤ x * n → x * n < m + 1 →
      |(m : ℝ) / n - x| ≤ 1 / n := fun m x h1 h2 => by
    have e : (m : ℝ) / n - x = ((m : ℝ) - x * n) / n := by
      rw [sub_div, mul_div_assoc, div_self hnR.ne', mul_one]
    rw [e, abs_div, abs_of_pos hnR]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hnR.le
  have hstep1 : uniformAvg p q (fun I J => |(subRank B I J : ℝ) / n - min a b|) ≤
      (min (p : ℝ) q + 1) / n + (-1 / n) * V := by
    rw [hV, ← uniformAvg_affine hpn hqn]
    refine uniformAvg_le_of_le fun I hI J hJ => ?_
    rw [Finset.mem_powersetCard] at hI hJ
    have hr : (subRank B I J : ℝ) ≤ min (p : ℝ) q :=
      le_min (by rw [← hI.2]; exact_mod_cast subRank_le_card_left B I J)
        (by rw [← hJ.2]; exact_mod_cast subRank_le_card_right B I J)
    have hR : (subRank B I J : ℝ) / n ≤ min (p : ℝ) q / n :=
      div_le_div_of_nonneg_right hr hnR.le
    have hm : |min (p : ℝ) q / n - min a b| ≤ 1 / n := by
      rw [← min_div_div_right hnR.le]
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hfrac p a hp1 hp2)
        (hfrac q b hq1 hq2))
    have e : (min (p : ℝ) q + 1) / n + (-1 / n) * (subRank B I J : ℝ) =
        min (p : ℝ) q / n + 1 / n - (subRank B I J : ℝ) / n := by ring
    have hm' := abs_le.mp hm
    rw [e, abs_le]
    constructor <;> linarith [hm'.1, hm'.2]
  obtain ⟨a', ha'⟩ : ∃ a', a' = max (a - ε) 0 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = max (b - ε) 0 := ⟨_, rfl⟩
  have hal : a - ε ≤ a' := by
    rw [ha']
    exact le_max_left _ _
  have hbl : b - ε ≤ b' := by
    rw [hb']
    exact le_max_left _ _
  have ha'0 : 0 ≤ a' := by
    rw [ha']
    exact le_max_right _ _
  have ha'1 : a' ≤ 1 := by
    rw [ha']
    exact max_le (by linarith) zero_le_one
  have hb'0 : 0 ≤ b' := by
    rw [hb']
    exact le_max_right _ _
  have hb'1 : b' ≤ 1 := by
    rw [hb']
    exact max_le (by linarith) zero_le_one
  have hV0 : 0 ≤ V := by
    rw [hV, ← uniformAvg_const hpn hqn 0]
    exact uniformAvg_le_of_le fun I _ J _ => Nat.cast_nonneg _
  have hcmp : bernoulliAvg a' b' (fun I J => (subRank B I J : ℝ)) ≤
      bernoulliAvg a' b' (fun I J : Finset (Fin n) => V + n * (if p < I.card then 1 else 0) +
        n * (if q < J.card then 1 else 0)) := by
    rw [bernoulliAvg_eq_sum_uniformAvg, bernoulliAvg_eq_sum_uniformAvg]
    refine Finset.sum_le_sum fun p' hp' => Finset.sum_le_sum fun q' hq' => ?_
    rw [Finset.mem_range] at hp' hq'
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (pow_nonneg ha'0 _)) (pow_nonneg (by linarith) _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb'0 _))
        (pow_nonneg (by linarith) _)))
    have hI1 : ∀ I : Finset (Fin n), (0 : ℝ) ≤ if p < I.card then 1 else 0 := fun I => by
      split_ifs <;> norm_num
    have hJ1 : ∀ J : Finset (Fin n), (0 : ℝ) ≤ if q < J.card then 1 else 0 := fun J => by
      split_ifs <;> norm_num
    by_cases hpq : p' ≤ p ∧ q' ≤ q
    · calc uniformAvg p' q' (fun I J => (subRank B I J : ℝ)) ≤ V := by
            rw [hV]
            exact uniformAvg_mono (fun I I' J J' hI hJ => by
              exact_mod_cast subRank_mono B hI hJ) hpq.1 hpn hpq.2 hqn
        _ = uniformAvg p' q' (fun _ _ => V) := (uniformAvg_const (by omega) (by omega) V).symm
        _ ≤ _ := uniformAvg_le_of_le fun I _ J _ =>
            le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
              (hI1 I))) (mul_nonneg (Nat.cast_nonneg _) (hJ1 J))
    · calc uniformAvg p' q' (fun I J => (subRank B I J : ℝ)) ≤
            uniformAvg p' q' (fun _ _ => (n : ℝ)) :=
          uniformAvg_le_of_le fun I _ J _ => by exact_mod_cast subRank_le B I J
        _ ≤ _ := uniformAvg_le_of_le fun I hI J hJ => by
            rw [Finset.mem_powersetCard] at hI hJ
            obtain ⟨-, hIc⟩ := hI
            obtain ⟨-, hJc⟩ := hJ
            have h1 := mul_nonneg (Nat.cast_nonneg n) (hI1 I)
            have h2 := mul_nonneg (Nat.cast_nonneg n) (hJ1 J)
            rcases not_and_or.mp hpq with h | h
            · rw [ite_eq_left (by omega : p < I.card)]
              linarith
            · rw [ite_eq_left (by omega : q < J.card)]
              linarith
  have hsum : bernoulliAvg a' b' (fun I J : Finset (Fin n) =>
        V + n * (if p < I.card then 1 else 0) +
        n * (if q < J.card then 1 else 0)) =
      V + n * bern a' univ (fun I : Finset (Fin n) => if p < I.card then 1 else 0) +
        n * bern b' univ (fun J : Finset (Fin n) => if q < J.card then 1 else 0) := by
    rw [bernoulliAvg_eq_bern]
    simp only [bern_add, bern_const, bern_const_mul]
  have hPa := bern_card_gt_floor_le ha1 hε hn
  have hPb := bern_card_gt_floor_le hb1 hε hn
  rw [← hp, ← ha'] at hPa
  rw [← hq, ← hb'] at hPb
  have hu' := hu a' b' ha'0 ha'1 hb'0 hb'1
  have hmin' : min a b - ε ≤ min a' b' :=
    le_min ((sub_le_sub_right (min_le_left a b) ε).trans hal)
      ((sub_le_sub_right (min_le_right a b) ε).trans hbl)
  have hEV : bernoulliAvg a' b' (fun I J => (subRank B I J : ℝ)) / n ≤
      V / n + bern a' univ (fun I : Finset (Fin n) => if p < I.card then 1 else 0) +
        bern b' univ (fun J : Finset (Fin n) => if q < J.card then 1 else 0) := by
    rw [div_le_iff₀ hnR]
    calc bernoulliAvg a' b' (fun I J => (subRank B I J : ℝ)) ≤ _ := hcmp
      _ = _ := hsum
      _ = _ := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hnR.ne']
        ring
  have hMn : min (p : ℝ) q / n ≤ min a b := by
    rw [← min_div_div_right hnR.le]
    exact min_le_min ((div_le_iff₀ hnR).mpr hp1) ((div_le_iff₀ hnR).mpr hq1)
  have e : (min (p : ℝ) q + 1) / n + (-1 / n) * V = min (p : ℝ) q / n + 1 / n - V / n := by
    ring
  have h4 : (1 : ℝ) / (4 * ε ^ 2 * n) = 1 / (2 * ε ^ 2 * n) / 2 := by
    rw [div_div, show (2 : ℝ) * ε ^ 2 * n * 2 = 4 * ε ^ 2 * n by ring]
  rw [e] at hstep1
  linarith

end Deviation

section RandomRank

universe u

theorem random_submatrix_rank : Statements.RandomSubmatrixRank.{u} := by
  intro K _
  refine ⟨fun d A hA hA' ε hε => ?_, fun d A hA k a b _ _ _ _ => monomial_bernoulliAvg hA k a b,
    fun k a b ha hab hb => fullRank_prob_le k ha hab hb⟩
  have hd2 := two_le_of_not_isMonomial hA hA'
  have hd : 0 < d := by omega
  obtain ⟨k₁, hk₁⟩ := abs_bernoulliAvg_sub_le hA hA' (show 0 < ε / 4 by positivity)
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 / ε ^ 2 + 32 / ε ^ 3 + 4 / ε)
  refine ⟨max k₁ k₂, fun k hk a b ha0 ha1 hb0 hb1 => ?_⟩
  have hk1 : k₁ ≤ k := le_of_max_le_left hk
  have hk2 : k₂ ≤ k := le_of_max_le_right hk
  have hNpos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hd) k
  have hNk : (k₂ : ℝ) < (d : ℝ) ^ k := by
    have h := Nat.lt_pow_self (n := k) (by omega : 1 < d)
    have h' : (k : ℝ) < ((d ^ k : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_pow] at h'
    exact lt_of_le_of_lt (by exact_mod_cast hk2) h'
  have hX1 : 2 / ε ^ 2 ≤ (d : ℝ) ^ k := by
    have : 0 ≤ 32 / ε ^ 3 := by positivity
    have : 0 ≤ 4 / ε := by positivity
    linarith
  have hX2 : 32 / ε ^ 3 ≤ (d : ℝ) ^ k := by
    have : 0 ≤ 2 / ε ^ 2 := by positivity
    have : 0 ≤ 4 / ε := by positivity
    linarith
  have hX3 : 4 / ε ≤ (d : ℝ) ^ k := by
    have : 0 ≤ 2 / ε ^ 2 := by positivity
    have : 0 ≤ 32 / ε ^ 3 := by positivity
    linarith
  have hY1 : 2 ≤ (d : ℝ) ^ k * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hX1
  have hY2 : 32 ≤ (d : ℝ) ^ k * ε ^ 3 := (div_le_iff₀ (by positivity)).mp hX2
  have hY3 : 4 ≤ (d : ℝ) ^ k * ε := (div_le_iff₀ hε).mp hX3
  have hn : 0 < d ^ k := pow_pos hd k
  have hu : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      min a b - bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) /
        ((d ^ k : ℕ) : ℝ) ≤ ε / 4 := fun a b ha0 ha1 hb0 hb1 => by
    have h := abs_le.mp (hk₁ k hk1 a b ha0 ha1 hb0 hb1)
    rw [Nat.cast_pow]
    linarith [h.1]
  refine ⟨(hk₁ k hk1 a b ha0 ha1 hb0 hb1).trans (by linarith), ?_, ?_⟩
  · have h := bernoulliAvg_abs_le (kronPow A k) hn ha0 ha1 hb0 hb1 (show 0 < ε / 4 by positivity)
    have hu' := hu a b ha0 ha1 hb0 hb1
    rw [Nat.cast_pow] at h hu'
    have h1 : 1 / (4 * (d : ℝ) ^ k * (ε / 4)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · have h := uniformAvg_abs_le (kronPow A k) hn hu ha0 ha1 hb0 hb1 (show 0 < ε / 4 by positivity)
    rw [Nat.cast_pow] at h
    have h1 : 1 / (2 * (ε / 4) ^ 2 * (d : ℝ) ^ k) ≤ ε / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : 1 / (d : ℝ) ^ k ≤ ε / 4 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      nlinarith
    linarith

end RandomRank

end B0061
