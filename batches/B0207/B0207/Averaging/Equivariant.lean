module

public import B0207.Averaging.Similarity
public import B0207.Ultra.Sequences
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology

section Rows

variable {I J : Type*} {Z : J → Type*} [∀ j, NormedAddCommGroup (Z j)]

def flattenRows (row : I → PiLp 2 Z) : PiLp 2 (fun β : I × J => Z β.2) :=
  WithLp.toLp 2 fun β => row β.1 β.2

theorem norm_flattenRows_sq [Fintype I] [Fintype J] (row : I → PiLp 2 Z) :
    ‖flattenRows row‖ ^ 2 = ∑ u, ‖row u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem flattenRows_sub (row row' : I → PiLp 2 Z) :
    flattenRows (row - row') = flattenRows row - flattenRows row' := rfl

theorem flattenRows_smul [∀ j, NormedSpace ℝ (Z j)] (c : ℝ) (row : I → PiLp 2 Z) :
    flattenRows (c • row) = c • flattenRows row := rfl

theorem flattenRows_zero : flattenRows (0 : I → PiLp 2 Z) = 0 := rfl

def permuteRows [Fintype I] [Fintype J] [∀ j, NormedSpace ℝ (Z j)] (π : I ≃ I) :
    PiLp 2 (fun β : I × J => Z β.2) →ₗᵢ[ℝ] PiLp 2 (fun β : I × J => Z β.2) where
  toFun v := WithLp.toLp 2 fun β => v (π β.1, β.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have h : ‖(WithLp.toLp 2 fun β : I × J => v (π β.1, β.2) :
        PiLp 2 (fun β : I × J => Z β.2))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp (π.prodCongr (Equiv.refl J)) (fun β => ‖v β‖ ^ 2)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem permuteRows_flattenRows [Fintype I] [Fintype J] [∀ j, NormedSpace ℝ (Z j)] (π : I ≃ I)
    (row : I → PiLp 2 Z) :
    permuteRows π (flattenRows row) = flattenRows fun u => row (π u) := rfl

end Rows

variable {J : ℕ → Type} [∀ m, Fintype (J m)] {Z : ∀ m, J m → Type}
  [∀ m j, NormedAddCommGroup (Z m j)] [∀ m j, NormedSpace ℝ (Z m j)]

abbrev AveragedSpace (Z : ∀ m, J m → Type) (m : ℕ) : Type :=
  PiLp 2 (fun β : foelnerSet m × J m => Z m β.2)

structure AveragingData (J : ℕ → Type) [∀ m, Fintype (J m)] (Z : ∀ m, J m → Type)
    [∀ m j, NormedAddCommGroup (Z m j)] [∀ m j, NormedSpace ℝ (Z m j)] where
  f : ∀ m, ℝ × ℝ × ℝ → PiLp 2 (Z m)
  K : ℕ → Finset (ℝ × ℝ × ℝ)
  L : ℝ
  L_nonneg : 0 ≤ L
  zero_mem : ∀ m, (0 : ℝ × ℝ × ℝ) ∈ K m
  exhaust : ∀ g ∈ dyadicPoints, ∀ᶠ m in atTop, g ∈ K m
  lipschitz : ∀ m, ∀ u ∈ foelnerSet m, ∀ g ∈ K m, ∀ h ∈ K m,
    ‖f m (similarityAct u g) - f m (similarityAct u h)‖ ≤
      L * heisenbergDist (similarityAct u g) (similarityAct u h)

namespace AveragingData

variable (A : AveragingData J Z)

def rowScale (m : ℕ) (u : foelnerSet m) : ℝ :=
  (Real.sqrt (foelnerSet m).card)⁻¹ * ((2 : ℝ) ^ (u : Similarity).2)⁻¹

theorem rowScale_nonneg (m : ℕ) (u : foelnerSet m) : 0 ≤ rowScale m u := by
  unfold rowScale
  have : (0 : ℝ) < 2 ^ (u : Similarity).2 := zpow_pos two_pos _
  positivity

def row (m : ℕ) (g : ℝ × ℝ × ℝ) (u : foelnerSet m) : PiLp 2 (Z m) :=
  rowScale m u • (A.f m (similarityAct u g) - A.f m (similarityAct u 0))

theorem row_sub_row (m : ℕ) (g h : ℝ × ℝ × ℝ) (u : foelnerSet m) :
    A.row m g u - A.row m h u =
      rowScale m u • (A.f m (similarityAct u g) - A.f m (similarityAct u h)) := by
  rw [row, row, ← smul_sub]
  congr 1
  abel

theorem norm_row_sub_row_le (m : ℕ) {g h : ℝ × ℝ × ℝ} (hg : g ∈ A.K m) (hh : h ∈ A.K m)
    (u : foelnerSet m) :
    ‖A.row m g u - A.row m h u‖ ≤
      (Real.sqrt (foelnerSet m).card)⁻¹ * (A.L * heisenbergDist g h) := by
  rw [row_sub_row, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rowScale_nonneg m u)]
  have hl := A.lipschitz m u u.2 g hg h hh
  rw [heisenbergDist_similarityAct] at hl
  have h2 : (0 : ℝ) < 2 ^ (u : Similarity).2 := zpow_pos two_pos _
  calc rowScale m u * ‖A.f m (similarityAct u g) - A.f m (similarityAct u h)‖ ≤
      rowScale m u * (A.L * (2 ^ (u : Similarity).2 * heisenbergDist g h)) :=
        mul_le_mul_of_nonneg_left hl (rowScale_nonneg m u)
    _ = _ := by
        unfold rowScale
        field_simp

def averaged (m : ℕ) (g : ℝ × ℝ × ℝ) : AveragedSpace Z m := by
  classical
  exact if g ∈ A.K m then flattenRows (A.row m g) else 0

theorem averaged_of_mem {m : ℕ} {g : ℝ × ℝ × ℝ} (hg : g ∈ A.K m) :
    A.averaged m g = flattenRows (A.row m g) := by
  simp [averaged, hg]

omit [∀ m j, NormedSpace ℝ (Z m j)] in
theorem norm_flattenRows_le {m : ℕ} (row : foelnerSet m → PiLp 2 (Z m)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u, ‖row u‖ ≤ (Real.sqrt (foelnerSet m).card)⁻¹ * B) : ‖flattenRows row‖ ≤ B := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hB ?_
  rw [norm_flattenRows_sq]
  have hc : ∀ u, ‖row u‖ ^ 2 ≤ ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 := by
    intro u
    have := pow_le_pow_left₀ (norm_nonneg _) (h u) 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
  calc ∑ u, ‖row u‖ ^ 2 ≤ ∑ _u : foelnerSet m, ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 :=
        Finset.sum_le_sum fun u _ => hc u
    _ = ((foelnerSet m).card : ℝ) * ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]
    _ ≤ B ^ 2 := by
        rcases eq_or_ne ((foelnerSet m).card : ℝ) 0 with h0 | h0
        · rw [h0, zero_mul, zero_mul]
          positivity
        · rw [mul_inv_cancel₀ h0, one_mul]

theorem norm_averaged_sub_le {m : ℕ} {g h : ℝ × ℝ × ℝ} (hg : g ∈ A.K m) (hh : h ∈ A.K m) :
    ‖A.averaged m g - A.averaged m h‖ ≤ A.L * heisenbergDist g h := by
  rw [A.averaged_of_mem hg, A.averaged_of_mem hh, ← flattenRows_sub]
  exact norm_flattenRows_le _ (mul_nonneg A.L_nonneg (heisenbergDist_nonneg g h))
    fun u => A.norm_row_sub_row_le m hg hh u

theorem averaged_zero (m : ℕ) : A.averaged m 0 = 0 := by
  rw [A.averaged_of_mem (A.zero_mem m)]
  have : A.row m 0 = 0 := by
    funext u
    simp [row]
  rw [this, flattenRows_zero]

theorem norm_averaged_le (m : ℕ) (g : ℝ × ℝ × ℝ) :
    ‖A.averaged m g‖ ≤ A.L * heisenbergDist g 0 := by
  classical
  by_cases hg : g ∈ A.K m
  · have := A.norm_averaged_sub_le hg (A.zero_mem m)
    rwa [A.averaged_zero, sub_zero] at this
  · simp only [averaged, hg, ↓reduceIte, norm_zero]
    exact mul_nonneg A.L_nonneg (heisenbergDist_nonneg g 0)

theorem isBoundedSequence_averaged (g : ℝ × ℝ × ℝ) :
    IsBoundedSequence fun m => A.averaged m g :=
  ⟨A.L * heisenbergDist g 0, fun m => A.norm_averaged_le m g⟩

def map (g : ℝ × ℝ × ℝ) : Ultraproduct (AveragedSpace Z) hyperfilterNat :=
  ultraOf (fun m => A.averaged m g) (A.isBoundedSequence_averaged g)

theorem map_sub (g h : ℝ × ℝ × ℝ) :
    A.map g - A.map h = ultraOf (fun m => A.averaged m g - A.averaged m h)
      ((A.isBoundedSequence_averaged g).sub (A.isBoundedSequence_averaged h)) := by
  rw [map, map, ← ultraOf_sub]
  rfl

theorem norm_map_sub_le {g h : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (hh : h ∈ dyadicPoints) :
    ‖A.map g - A.map h‖ ≤ A.L * heisenbergDist g h := by
  rw [map_sub]
  refine norm_ultraOf_le _ (eventually_hyperfilterNat ?_)
  filter_upwards [A.exhaust g hg, A.exhaust h hh] with m hgm hhm
  exact A.norm_averaged_sub_le hgm hhm

theorem le_norm_map_sub {g h : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (hh : h ∈ dyadicPoints)
    {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ᶠ m in atTop, ∀ u ∈ foelnerSet m, c * heisenbergDist (similarityAct u g)
      (similarityAct u h) ≤ ‖A.f m (similarityAct u g) - A.f m (similarityAct u h)‖) :
    c * heisenbergDist g h ≤ ‖A.map g - A.map h‖ := by
  rw [map_sub]
  refine le_norm_ultraOf _ (eventually_hyperfilterNat ?_)
  filter_upwards [A.exhaust g hg, A.exhaust h hh, hlow, eventually_ge_atTop 1] with
    m hgm hhm hl hm1
  have hcard : (0 : ℝ) < (foelnerSet m).card := by
    have : 0 < (foelnerSet m).card := by
      rw [card_foelnerSet]
      refine Nat.mul_pos (Finset.card_pos.mpr ⟨0, ?_⟩) (by omega)
      simp [foelnerBox]
    exact_mod_cast this
  rw [A.averaged_of_mem hgm, A.averaged_of_mem hhm, ← flattenRows_sub]
  have hd := mul_nonneg hc (heisenbergDist_nonneg g h)
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_flattenRows_sq]
  have hrow : ∀ u : foelnerSet m, ((foelnerSet m).card : ℝ)⁻¹ * (c * heisenbergDist g h) ^ 2 ≤
      ‖(A.row m g - A.row m h) u‖ ^ 2 := by
    intro u
    rw [Pi.sub_apply, row_sub_row, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (rowScale_nonneg m u)]
    have hu := hl u u.2
    rw [heisenbergDist_similarityAct] at hu
    have h2 : (0 : ℝ) < 2 ^ (u : Similarity).2 := zpow_pos two_pos _
    have key : (Real.sqrt (foelnerSet m).card)⁻¹ * (c * heisenbergDist g h) ≤
        rowScale m u * ‖A.f m (similarityAct u g) - A.f m (similarityAct u h)‖ := by
      unfold rowScale
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_eq_div, le_div_iff₀ h2]
      linarith
    have := pow_le_pow_left₀ (by positivity) key 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
  calc (c * heisenbergDist g h) ^ 2 =
      ∑ _u : foelnerSet m, ((foelnerSet m).card : ℝ)⁻¹ * (c * heisenbergDist g h) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hcard.ne', one_mul]
    _ ≤ _ := Finset.sum_le_sum fun u _ => hrow u

def permutation (m : ℕ) (σ : Similarity) : foelnerSet m ≃ foelnerSet m :=
  (exists_foelnerPerm m σ).choose

theorem permutation_apply {m : ℕ} {σ : Similarity} {u : foelnerSet m}
    (hu : similarityMul u σ ∈ foelnerSet m) :
    (permutation m σ u : Similarity) = similarityMul u σ :=
  (exists_foelnerPerm m σ).choose_spec u hu

def transport (Z : ∀ m, J m → Type) [∀ m j, NormedAddCommGroup (Z m j)]
    [∀ m j, NormedSpace ℝ (Z m j)] (σ : Similarity) :
    Ultraproduct (AveragedSpace Z) hyperfilterNat → Ultraproduct (AveragedSpace Z) hyperfilterNat :=
  ultraMap fun m => permuteRows (Z := Z m) (permutation m σ)

theorem map_equivariant {σ : Similarity} (hσ : σ.1 ∈ dyadicPoints) {g h : ℝ × ℝ × ℝ}
    (hg : g ∈ dyadicPoints) (hh : h ∈ dyadicPoints) :
    A.map (similarityAct σ g) - A.map (similarityAct σ h) =
      (2 : ℝ) ^ σ.2 • transport Z σ (A.map g - A.map h) := by
  obtain ⟨C, hC, n₀, hF⟩ := foelner σ hσ
  rw [A.map_sub g h, transport, ultraMap_ultraOf, ← ultraOf_smul, A.map_sub]
  refine ultraOf_eq_of_tendsto _ _ (tendsto_hyperfilterNat ?_)
  set r : ℝ := (2 : ℝ) ^ σ.2
  have hr : 0 < r := zpow_pos two_pos _
  set B : ℝ := 2 * A.L * r * heisenbergDist g h
  have hB : 0 ≤ B := by
    have := A.L_nonneg
    have := heisenbergDist_nonneg g h
    positivity
  have hbound : ∀ᶠ m in atTop, ‖A.averaged m (similarityAct σ g) -
      A.averaged m (similarityAct σ h) - (r • (permuteRows (Z := Z m) (permutation m σ))
        (A.averaged m g - A.averaged m h))‖ ≤ Real.sqrt (C * B ^ 2 / m) := by
    filter_upwards [A.exhaust g hg, A.exhaust h hh,
      A.exhaust _ (similarityAct_mem_dyadicPoints hσ hg),
      A.exhaust _ (similarityAct_mem_dyadicPoints hσ hh), eventually_ge_atTop (max n₀ 1)] with
      m hgm hhm hsg hsh hm
    classical
    have hm1 : 1 ≤ m := le_of_max_le_right hm
    rw [A.averaged_of_mem hgm, A.averaged_of_mem hhm, A.averaged_of_mem hsg,
      A.averaged_of_mem hsh, ← flattenRows_sub, ← flattenRows_sub, permuteRows_flattenRows,
      ← flattenRows_smul, ← flattenRows_sub]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_flattenRows_sq]
    set bad := Finset.univ.filter fun u : foelnerSet m => similarityMul u σ ∉ foelnerSet m
    have hzero : ∀ u ∉ bad, ‖(A.row m (similarityAct σ g) - A.row m (similarityAct σ h) -
        r • fun u => (A.row m g - A.row m h) (permutation m σ u)) u‖ ^ 2 = 0 := by
      intro u hu
      have hgood : similarityMul u σ ∈ foelnerSet m := by
        simpa [bad] using hu
      have hp := permutation_apply hgood
      simp only [Pi.sub_apply, Pi.smul_apply]
      rw [row_sub_row, row_sub_row, smul_smul, hp, similarityAct_similarityMul,
        similarityAct_similarityMul]
      have : r * rowScale m (permutation m σ u) = rowScale m u := by
        simp only [rowScale, r, hp, similarityMul]
        rw [zpow_add₀ (two_ne_zero' ℝ)]
        have : (0 : ℝ) < 2 ^ (u : Similarity).2 := zpow_pos two_pos _
        field_simp
      rw [this, sub_self, norm_zero]
      norm_num
    have hbadb : ∀ u, ‖(A.row m (similarityAct σ g) - A.row m (similarityAct σ h) -
        r • fun u => (A.row m g - A.row m h) (permutation m σ u)) u‖ ^ 2 ≤
          ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 := by
      intro u
      simp only [Pi.sub_apply, Pi.smul_apply]
      have e1 := A.norm_row_sub_row_le m hsg hsh u
      have e2 := A.norm_row_sub_row_le m hgm hhm (permutation m σ u)
      rw [heisenbergDist_similarityAct] at e1
      have e3 : ‖A.row m (similarityAct σ g) u - A.row m (similarityAct σ h) u -
          r • (A.row m g (permutation m σ u) - A.row m h (permutation m σ u))‖ ≤
          (Real.sqrt (foelnerSet m).card)⁻¹ * B := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have := mul_le_mul_of_nonneg_left e2 hr.le
        simp only [B]
        nlinarith
      have := pow_le_pow_left₀ (norm_nonneg _) e3 2
      rwa [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
    have hcardpos : (0 : ℝ) < (foelnerSet m).card := by
      have : 0 < (foelnerSet m).card := by
        rw [card_foelnerSet]
        refine Nat.mul_pos (Finset.card_pos.mpr ⟨0, ?_⟩) (by omega)
        simp [foelnerBox]
      exact_mod_cast this
    have hbadcard : (bad.card : ℝ) = ((foelnerSet m).filter
        fun u => similarityMul u σ ∉ foelnerSet m).card := by
      congr 1
      simp only [bad]
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_coe_sort (foelnerSet m)
        (fun u => if similarityMul u σ ∉ foelnerSet m then 1 else 0)
    have hF' := hF m (le_of_max_le_left hm)
    rw [← hbadcard] at hF'
    calc ∑ u, _ = ∑ u ∈ bad, ‖(A.row m (similarityAct σ g) - A.row m (similarityAct σ h) -
          r • fun u => (A.row m g - A.row m h) (permutation m σ u)) u‖ ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ bad) fun u _ hu => hzero u hu]
      _ ≤ ∑ _u ∈ bad, ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 :=
          Finset.sum_le_sum fun u _ => hbadb u
      _ = bad.card * ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ C * B ^ 2 / m := by
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
          rw [le_div_iff₀ hm0]
          have : (bad.card : ℝ) * m ≤ C * (foelnerSet m).card := by linarith
          calc (bad.card : ℝ) * ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 * m =
              ((bad.card : ℝ) * m) * ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 := by ring
            _ ≤ (C * (foelnerSet m).card) * ((foelnerSet m).card : ℝ)⁻¹ * B ^ 2 := by
                gcongr
            _ = C * B ^ 2 := by field_simp
  have hlim : Tendsto (fun m : ℕ => Real.sqrt (C * B ^ 2 / m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => C * B ^ 2 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hbound] with m hm
  simpa [Pi.smul_apply] using hm

end AveragingData

end

end B0207
