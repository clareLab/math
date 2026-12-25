module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0122

noncomputable def gridIndices (η : ℝ) (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m ^ 2)).filter fun k : ℕ => η * m ≤ k

noncomputable def gridPoints (η : ℝ) (m : ℕ) : Finset (ℝ × ℝ) :=
  (gridIndices η m ×ˢ gridIndices η m).image fun k => ((k.1 : ℝ) / m, (k.2 : ℝ) / m)

def gridScale (L : ℕ) : ℕ := Nat.sqrt (Nat.sqrt L)

theorem card_gridIndices_le (η : ℝ) (m : ℕ) : (gridIndices η m).card ≤ m ^ 2 :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem card_gridPoints_le (η : ℝ) (m : ℕ) : (gridPoints η m).card ≤ m ^ 2 * m ^ 2 :=
  Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul (card_gridIndices_le η m) (card_gridIndices_le η m)))

theorem gridScale_pow_le (L : ℕ) : gridScale L ^ 2 * gridScale L ^ 2 ≤ L := by
  have h1 : gridScale L ^ 2 ≤ Nat.sqrt L := Nat.sqrt_le' _
  have h2 : Nat.sqrt L * Nat.sqrt L ≤ L := Nat.sqrt_le _
  exact (Nat.mul_le_mul h1 h1).trans h2

theorem le_gridScale {M L : ℕ} (h : M ^ 2 * M ^ 2 ≤ L) : M ≤ gridScale L := by
  unfold gridScale
  rw [Nat.le_sqrt, Nat.le_sqrt]
  calc M * M * (M * M) = M ^ 2 * M ^ 2 := by ring
    _ ≤ L := h

theorem mem_gridIndices_ge {η : ℝ} {m k : ℕ} (hk : k ∈ gridIndices η m) :
    0 < m ∧ η ≤ (k : ℝ) / m := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk3, hk4⟩ := Finset.mem_Icc.mp hk1
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp at hk4
      omega
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact ⟨hm, (le_div_iff₀ hm').mpr hk2⟩

theorem mem_gridPoints_ge {η : ℝ} {m : ℕ} {g : ℝ × ℝ} (hg : g ∈ gridPoints η m) :
    η ≤ g.1 ∧ η ≤ g.2 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨hk1, hk2⟩ := Finset.mem_product.mp hk
  exact ⟨(mem_gridIndices_ge hk1).2, (mem_gridIndices_ge hk2).2⟩

theorem exists_gridIndex {η B ε₀ t : ℝ} (hη : 0 < η) {m : ℕ} (hm1 : B + 1 ≤ m)
    (hm2 : 1 / ε₀ ≤ m) (hε₀ : 0 < ε₀) (ht1 : η ≤ t) (ht2 : t ≤ B) :
    ∃ k ∈ gridIndices η m, |t - (k : ℝ) / m| ≤ ε₀ := by
  have hm0 : (0 : ℝ) < m := by linarith
  have htm : 0 < t * m := mul_pos (by linarith) hm0
  have hk1 : t * m ≤ (⌈t * m⌉₊ : ℝ) := Nat.le_ceil _
  have hk2 : (⌈t * m⌉₊ : ℝ) < t * m + 1 := Nat.ceil_lt_add_one htm.le
  refine ⟨⌈t * m⌉₊, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_pos.mpr htm, ?_⟩, ?_⟩, ?_⟩
  · rw [Nat.ceil_le]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ (m : ℝ) by linarith) hm0.le]
  · linarith [mul_le_mul_of_nonneg_right ht1 hm0.le]
  · have e1 : t ≤ (⌈t * m⌉₊ : ℝ) / m := (le_div_iff₀ hm0).mpr hk1
    have e2 : (⌈t * m⌉₊ : ℝ) / m < t + 1 / m := by
      rw [div_lt_iff₀ hm0, add_mul, one_div_mul_cancel hm0.ne']
      exact hk2
    have e3 : 1 / (m : ℝ) ≤ ε₀ := (one_div_le hm0 hε₀).mpr hm2
    rw [abs_le]
    constructor <;> linarith

theorem exists_gridPoint {η B ε₀ : ℝ} (hη : 0 < η) {m : ℕ} (hm1 : B + 1 ≤ m)
    (hm2 : 1 / ε₀ ≤ m) (hε₀ : 0 < ε₀) {x : ℝ × ℝ} (hx : x ∈ Set.Icc η B ×ˢ Set.Icc η B) :
    ∃ g ∈ gridPoints η m, |x.1 - g.1| ≤ ε₀ ∧ |x.2 - g.2| ≤ ε₀ := by
  obtain ⟨k₁, hk₁, h₁⟩ := exists_gridIndex hη hm1 hm2 hε₀ hx.1.1 hx.1.2
  obtain ⟨k₂, hk₂, h₂⟩ := exists_gridIndex hη hm1 hm2 hε₀ hx.2.1 hx.2.2
  exact ⟨((k₁ : ℝ) / m, (k₂ : ℝ) / m),
    Finset.mem_image.mpr ⟨(k₁, k₂), Finset.mem_product.mpr ⟨hk₁, hk₂⟩, rfl⟩, h₁, h₂⟩

theorem gridPoints_dense {η : ℝ} (hη : 0 < η) (B ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ L₁ : ℕ, ∀ L ≥ L₁, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B,
      ∃ g ∈ gridPoints η (gridScale L), |x.1 - g.1| ≤ ε₀ ∧ |x.2 - g.2| ≤ ε₀ := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max (B + 1) (1 / ε₀))
  refine ⟨M ^ 2 * M ^ 2, fun L hL x hx => ?_⟩
  have hML : (M : ℝ) ≤ gridScale L := by exact_mod_cast le_gridScale hL
  exact exists_gridPoint hη ((le_max_left _ _).trans (hM.trans hML))
    ((le_max_right _ _).trans (hM.trans hML)) hε₀ hx

theorem card_gridPoints_scale_le (η : ℝ) (L : ℕ) :
    ((gridPoints η (gridScale L)).card : ℝ) ≤ L := by
  exact_mod_cast (card_gridPoints_le η _).trans (gridScale_pow_le L)

end B0122
