module

public import B0118.Colouring.Barrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]

def constraintMap (T : Finset E) (f₀ f₁ f₂ : E → ℝ) :
    EuclideanSpace ℝ T →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun y := ![∑ t : T, y t * f₀ t, ∑ t : T, y t * f₁ t, ∑ t : T, y t * f₂ t]
  map_add' y y' := by
    ext i
    fin_cases i <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' r y := by
    ext i
    fin_cases i <;> simp [Finset.mul_sum, mul_assoc]

omit [Fintype E] [DecidableEq E] in
theorem inner_toLp_eq_sum {T : Finset E} (y : EuclideanSpace ℝ T) (c : T → ℝ) :
    inner ℝ y (WithLp.toLp 2 c) = ∑ t, c t * y t := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem exists_unit_vector_quadratic_le {ι : Type} [Fintype ι] (T : Finset E)
    (hT : 4 ≤ T.card) (f₀ f₁ f₂ : E → ℝ) (ω ω' : ι → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (hω' : ∀ i, 0 ≤ ω' i) (c c' : ι → E → ℝ) :
    ∃ y : E → ℝ, ∑ e, y e ^ 2 = 1 ∧ (∀ e ∉ T, y e = 0) ∧ ∑ e, y e * f₀ e = 0 ∧
      ∑ e, y e * f₁ e = 0 ∧ ∑ e, y e * f₂ e = 0 ∧
      ((T.card : ℝ) - 3) * (∑ i, ω i * (∑ e, y e * c i e) ^ 2 +
        ∑ i, ω' i * (∑ e, y e * c' i e) ^ 2) ≤
        ∑ i, ω i * ∑ e ∈ T, c i e ^ 2 + ∑ i, ω' i * ∑ e ∈ T, c' i e ^ 2 := by
  set φ := constraintMap T f₀ f₁ f₂
  set K := LinearMap.ker φ
  have hdim : T.card ≤ Module.finrank ℝ K + 3 := by
    have h1 : Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ K =
        Module.finrank ℝ (EuclideanSpace ℝ T) := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank ℝ (LinearMap.range φ) ≤ 3 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa [Module.finrank_fintype_fun_eq_card] using this
    rw [finrank_euclideanSpace, Fintype.card_coe] at h1
    omega
  set D := Module.finrank ℝ K with hD
  have hD0 : 0 < D := by omega
  set ob := stdOrthonormalBasis ℝ K
  set v : Fin D → EuclideanSpace ℝ T := fun j => (ob j : EuclideanSpace ℝ T)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.1 ob.orthonormal i j
  set F : Fin D → ℝ := fun j => ∑ i, ω i * (∑ t, v j t * c i t) ^ 2 +
    ∑ i, ω' i * (∑ t, v j t * c' i t) ^ 2 with hF
  have hbessel : ∀ d : ι → E → ℝ, ∀ i, ∑ j, (∑ t, v j t * d i t) ^ 2 ≤ ∑ e ∈ T, d i e ^ 2 := by
    intro d i
    have hb := hv.sum_inner_products_le (WithLp.toLp 2 fun t : T => d i t) (s := univ)
    have e1 : ∀ j, ‖inner ℝ (v j) (WithLp.toLp 2 fun t : T => d i t)‖ ^ 2 =
        (∑ t, v j t * d i t) ^ 2 := by
      intro j
      rw [Real.norm_eq_abs, sq_abs, inner_toLp_eq_sum]
      simp only [mul_comm]
    have e2 : ‖(WithLp.toLp 2 fun t : T => d i t : EuclideanSpace ℝ T)‖ ^ 2 =
        ∑ e ∈ T, d i e ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_sum]
      rw [← Finset.sum_coe_sort T]
      simp only [sq]
    simp only [e1, e2] at hb
    exact hb
  have hsumF : ∑ j, F j ≤
      ∑ i, ω i * ∑ e ∈ T, c i e ^ 2 + ∑ i, ω' i * ∑ e ∈ T, c' i e ^ 2 := by
    simp only [hF, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ω' i * (∑ t, v j t * c' i t) ^ 2)]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hbessel c i) (hω i)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hbessel c' i) (hω' i)
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image univ F ⟨⟨0, hD0⟩, mem_univ _⟩
  have hFj : (D : ℝ) * F j ≤ ∑ j, F j := by
    have : ∑ _j' : Fin D, F j ≤ ∑ j', F j' := Finset.sum_le_sum fun j' _ => hj j' (mem_univ _)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hF0 : 0 ≤ F j := by
    simp only [hF]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hω i) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hω' i) (sq_nonneg _))
  set y : E → ℝ := fun e => if h : e ∈ T then v j ⟨e, h⟩ else 0 with hy
  have hconv : ∀ G : E → ℝ, ∑ e, y e * G e = ∑ t : T, v j t * G t := by
    intro G
    rw [← Finset.sum_subset (subset_univ T) fun e _ he => by simp [hy, he],
      ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [hy, t.2]
  have hker : φ (v j) = 0 := LinearMap.mem_ker.1 (ob j).2
  have hc0 : ∑ t : T, v j t * f₀ t = 0 := congrFun hker 0
  have hc1 : ∑ t : T, v j t * f₁ t = 0 := congrFun hker 1
  have hc2 : ∑ t : T, v j t * f₂ t = 0 := congrFun hker 2
  refine ⟨y, ?_, fun e he => by simp [hy, he], by rw [hconv]; exact hc0,
    by rw [hconv]; exact hc1, by rw [hconv]; exact hc2, ?_⟩
  · have h1 : inner ℝ (v j) (v j) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hv.1 j, one_pow]
    have h2 : inner ℝ (v j) (v j) = ∑ t, v j t * v j t := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    have h3 : ∑ e, y e ^ 2 = ∑ e, y e * y e := by simp only [sq]
    rw [h3, hconv]
    have h4 : ∑ t : T, v j t * y t = ∑ t, v j t * v j t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [hy, t.2]
    rw [h4, ← h2, h1]
  · have e1 : ∑ i, ω i * (∑ e, y e * c i e) ^ 2 + ∑ i, ω' i * (∑ e, y e * c' i e) ^ 2 = F j := by
      simp only [hF, hconv]
    rw [e1]
    have hD3 : (T.card : ℝ) - 3 ≤ D := by
      have : (T.card : ℝ) ≤ D + 3 := by exact_mod_cast hdim
      linarith
    calc ((T.card : ℝ) - 3) * F j ≤ D * F j := mul_le_mul_of_nonneg_right hD3 hF0
      _ ≤ _ := hFj.trans hsumF

variable {n : ℕ}

theorem sum_one_div_le_sqrt (_hn : 0 < n) {z : Fin n → ℝ} (hz2 : ∑ k, 1 / z k ^ 2 ≤ 1) :
    ∑ k, 1 / z k ≤ Real.sqrt n := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun k => 1 / z k)
  simp only [Finset.card_univ, Fintype.card_fin, _root_.one_div_pow] at h
  have h' : (∑ k, 1 / z k) ^ 2 ≤ n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (∑ k, 1 / z k) ^ 2 ≤ n * ∑ k, 1 / z k ^ 2 := h
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left hz2 hn0
      _ = n := mul_one _
  exact (le_abs_self _).trans (Real.abs_le_sqrt h')

omit [DecidableEq E] in
theorem sum_sum_sq_div_le {b : E → Fin n → ℝ} {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (hb : ∀ k, ∑ e, b e k ^ 2 ≤ 1) : ∑ e, ∑ k, b e k ^ 2 / q k ≤ ∑ k, 1 / q k := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hb k) (hq k).le

omit [DecidableEq E] in
theorem four_mul_card_filter_le (H : Finset E) {r : E → ℝ} (hr0 : ∀ e, 0 ≤ r e) {R : ℝ}
    (hR : 0 < R) (hsum : ∑ e, r e ≤ R) :
    4 * (H.filter fun e => 4 * R < r e * H.card).card ≤ H.card := by
  set B := H.filter fun e => 4 * R < r e * H.card
  have hH0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  have h1 : ∑ _e ∈ B, 4 * R ≤ ∑ e ∈ B, r e * H.card :=
    Finset.sum_le_sum fun e he => (Finset.mem_filter.1 he).2.le
  have h2 : ∑ e ∈ B, r e * H.card ≤ (∑ e, r e) * H.card := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ B) fun e _ _ => hr0 e) hH0
  have h3 : (∑ e, r e) * H.card ≤ R * H.card := mul_le_mul_of_nonneg_right hsum hH0
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h4 : (4 * B.card : ℝ) * R ≤ H.card * R := by nlinarith
  have h5 : (4 * B.card : ℝ) ≤ H.card := le_of_mul_le_mul_right h4 hR
  exact_mod_cast h5

omit [Fintype E] [DecidableEq E] in
theorem sum_weight_mul_sum_sq (T : Finset E) (b : E → Fin n → ℝ) (z : Fin n → ℝ) :
    ∑ k, ∑ l, 1 / (z k ^ 2 * z l) * ∑ e ∈ T, (b e k * b e l) ^ 2 =
      ∑ e ∈ T, (∑ k, b e k ^ 2 / z k ^ 2) * ∑ l, b e l ^ 2 / z l := by
  calc ∑ k, ∑ l, 1 / (z k ^ 2 * z l) * ∑ e ∈ T, (b e k * b e l) ^ 2 =
      ∑ k, ∑ l, ∑ e ∈ T, b e k ^ 2 / z k ^ 2 * (b e l ^ 2 / z l) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    _ = ∑ k, ∑ e ∈ T, ∑ l, b e k ^ 2 / z k ^ 2 * (b e l ^ 2 / z l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ e ∈ T, ∑ k, ∑ l, b e k ^ 2 / z k ^ 2 * (b e l ^ 2 / z l) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e _ => (Finset.sum_mul_sum _ _ _ _).symm

omit [DecidableEq E] in
theorem sum_mul_le_of_mem_filter (hn : 0 < n) (H T : Finset E)
    {b : E → Fin n → ℝ} {z : Fin n → ℝ} (hz : ∀ k, 0 < z k) (hz2 : ∑ k, 1 / z k ^ 2 ≤ 1)
    (hb : ∀ k, ∑ e, b e k ^ 2 ≤ 1) (hH : 0 < H.card)
    (hT : ∀ e ∈ T, (∑ l, b e l ^ 2 / z l) * H.card ≤ 4 * ∑ k, 1 / z k) :
    ∑ e ∈ T, (∑ k, b e k ^ 2 / z k ^ 2) * ∑ l, b e l ^ 2 / z l ≤
      4 * Real.sqrt n / H.card := by
  have hHr : (0 : ℝ) < H.card := by exact_mod_cast hH
  have hR := sum_one_div_le_sqrt hn hz2
  have hs0 : ∀ e, 0 ≤ ∑ k, b e k ^ 2 / z k ^ 2 := fun e =>
    Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (by have := hz k; positivity)
  have hs1 : ∑ e ∈ T, ∑ k, b e k ^ 2 / z k ^ 2 ≤ 1 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ T)
      fun e _ _ => hs0 e) ?_
    refine (sum_sum_sq_div_le (fun k => by have := hz k; positivity) hb).trans ?_
    exact hz2
  have hre : ∀ e ∈ T, ∑ l, b e l ^ 2 / z l ≤ 4 * Real.sqrt n / H.card := by
    intro e he
    rw [le_div_iff₀ hHr]
    linarith [hT e he]
  calc ∑ e ∈ T, (∑ k, b e k ^ 2 / z k ^ 2) * ∑ l, b e l ^ 2 / z l ≤
      ∑ e ∈ T, (∑ k, b e k ^ 2 / z k ^ 2) * (4 * Real.sqrt n / H.card) :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hre e he) (hs0 e)
    _ = (∑ e ∈ T, ∑ k, b e k ^ 2 / z k ^ 2) * (4 * Real.sqrt n / H.card) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (4 * Real.sqrt n / H.card) :=
        mul_le_mul_of_nonneg_right hs1 (by positivity)
    _ = _ := one_mul _

theorem exists_direction (hn : 0 < n) (H : Finset E) (hH : 12 ≤ H.card) (x : E → ℝ)
    (b c : E → Fin n → ℝ) (z w : Fin n → ℝ) (hz : ∀ k, 0 < z k) (hw : ∀ k, 0 < w k)
    (hz2 : ∑ k, 1 / z k ^ 2 ≤ 1) (hw2 : ∑ k, 1 / w k ^ 2 ≤ 1)
    (hb : ∀ k, ∑ e, b e k ^ 2 ≤ 1) (hc : ∀ k, ∑ e, c e k ^ 2 ≤ 1) :
    ∃ y : E → ℝ, ∑ e, y e ^ 2 = 1 ∧ (∀ e ∉ H, y e = 0) ∧ ∑ e, y e * x e = 0 ∧
      ∑ e, y e * ∑ k, b e k ^ 2 / z k ^ 2 = 0 ∧ ∑ e, y e * ∑ k, c e k ^ 2 / w k ^ 2 = 0 ∧
      ∑ k, ∑ l, (∑ e, y e * b e k * b e l) ^ 2 / (z k ^ 2 * z l) +
        ∑ k, ∑ l, (∑ e, y e * c e k * c e l) ^ 2 / (w k ^ 2 * w l) ≤
          32 * Real.sqrt n / (H.card : ℝ) ^ 2 := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  set R := ∑ k, 1 / z k with hRdef
  set R' := ∑ k, 1 / w k with hR'def
  have hRpos : 0 < R := Finset.sum_pos (fun k _ => one_div_pos.2 (hz k)) hne
  have hR'pos : 0 < R' := Finset.sum_pos (fun k _ => one_div_pos.2 (hw k)) hne
  set r : E → ℝ := fun e => ∑ l, b e l ^ 2 / z l with hr
  set r' : E → ℝ := fun e => ∑ l, c e l ^ 2 / w l with hr'
  have hr0 : ∀ e, 0 ≤ r e := fun e =>
    Finset.sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (hz l).le
  have hr'0 : ∀ e, 0 ≤ r' e := fun e =>
    Finset.sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (hw l).le
  have hB := four_mul_card_filter_le H hr0 hRpos (sum_sum_sq_div_le hz hb)
  have hB' := four_mul_card_filter_le H hr'0 hR'pos (sum_sum_sq_div_le hw hc)
  set T := H.filter fun e => r e * H.card ≤ 4 * R ∧ r' e * H.card ≤ 4 * R' with hTdef
  have hsub : H ⊆ T ∪ (H.filter fun e => 4 * R < r e * H.card) ∪
      (H.filter fun e => 4 * R' < r' e * H.card) := by
    intro e he
    by_cases h1 : r e * H.card ≤ 4 * R
    · by_cases h2 : r' e * H.card ≤ 4 * R'
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, h1, h2⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨he, lt_of_not_ge h2⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨he, lt_of_not_ge h1⟩))
  have hcard := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hT2 : H.card ≤ 2 * T.card := by omega
  have hT4 : 4 ≤ T.card := by omega
  have hTH : T ⊆ H := filter_subset _ _
  obtain ⟨y, hy1, hyT, hyx, hys, hys', hQ⟩ := exists_unit_vector_quadratic_le T hT4 x
    (fun e => ∑ k, b e k ^ 2 / z k ^ 2) (fun e => ∑ k, c e k ^ 2 / w k ^ 2)
    (fun kl : Fin n × Fin n => 1 / (z kl.1 ^ 2 * z kl.2))
    (fun kl : Fin n × Fin n => 1 / (w kl.1 ^ 2 * w kl.2))
    (fun kl => by have := hz kl.1; have := hz kl.2; positivity)
    (fun kl => by have := hw kl.1; have := hw kl.2; positivity)
    (fun kl e => b e kl.1 * b e kl.2) (fun kl e => c e kl.1 * c e kl.2)
  refine ⟨y, hy1, fun e he => hyT e fun h => he (hTH h), hyx, hys, hys', ?_⟩
  simp only [Fintype.sum_prod_type] at hQ
  rw [sum_weight_mul_sum_sq T b z, sum_weight_mul_sum_sq T c w] at hQ
  have hHpos : 0 < H.card := by omega
  have hHr : (0 : ℝ) < H.card := by exact_mod_cast hHpos
  have hS1 := sum_mul_le_of_mem_filter hn H T hz hz2 hb hHpos
    fun e he => (mem_filter.1 he).2.1
  have hS2 := sum_mul_le_of_mem_filter hn H T hw hw2 hc hHpos
    fun e he => (mem_filter.1 he).2.2
  set Q := ∑ k, ∑ l, (∑ e, y e * b e k * b e l) ^ 2 / (z k ^ 2 * z l) +
    ∑ k, ∑ l, (∑ e, y e * c e k * c e l) ^ 2 / (w k ^ 2 * w l) with hQdef
  have hQeq : ∑ k, ∑ l, 1 / (z k ^ 2 * z l) * (∑ e, y e * (b e k * b e l)) ^ 2 +
      ∑ k, ∑ l, 1 / (w k ^ 2 * w l) * (∑ e, y e * (c e k * c e l)) ^ 2 = Q := by
    rw [hQdef]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [mul_assoc]
      rw [one_div_mul_eq_div]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [mul_assoc]
      rw [one_div_mul_eq_div]
  rw [hQeq] at hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    refine add_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_)
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_)
    · have := hz k
      have := hz l
      positivity
    · have := hw k
      have := hw l
      positivity
  have hT3 : (H.card : ℝ) / 4 ≤ (T.card : ℝ) - 3 := by
    have h1 : (H.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hT2
    have h2 : (12 : ℝ) ≤ H.card := by exact_mod_cast hH
    linarith
  have h1 : (H.card : ℝ) / 4 * Q ≤ 8 * Real.sqrt n / H.card := by
    calc (H.card : ℝ) / 4 * Q ≤ ((T.card : ℝ) - 3) * Q := mul_le_mul_of_nonneg_right hT3 hQ0
      _ ≤ _ := hQ
      _ ≤ 4 * Real.sqrt n / H.card + 4 * Real.sqrt n / H.card := add_le_add hS1 hS2
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  calc Q * (H.card : ℝ) ^ 2 = 4 * H.card * ((H.card : ℝ) / 4 * Q) := by ring
    _ ≤ 4 * H.card * (8 * Real.sqrt n / H.card) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 32 * Real.sqrt n := by field_simp; ring

end

end B0118
