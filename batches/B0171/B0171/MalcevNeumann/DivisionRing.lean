module

public import B0171.MalcevNeumann.Ring
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

namespace B0171

noncomputable section

open Pointwise Function

namespace MalcevNeumannSeries

variable {F G : Type*} [DivisionRing F] [Group G] [LinearOrder G] [MulLeftStrictMono G]
  [MulRightStrictMono G]

theorem support_pow_subset (f : MalcevNeumannSeries F G) (k : ℕ) :
    support (f ^ k).coeff ⊆ List.prod '' {l | l.length = k ∧ ∀ y ∈ l, y ∈ support f.coeff} := by
  induction k with
  | zero =>
    intro x hx
    have : x = 1 := by
      by_contra h
      exact hx (by rw [pow_zero, one_def, coeff_single]; simp [h])
    exact ⟨[], by simp, by simp [this]⟩
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_subset _ _ hx
    obtain ⟨l, ⟨hl, hlS⟩, rfl⟩ := ih hu
    refine ⟨l ++ [v], ⟨by simp [hl], ?_⟩, by simp⟩
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hlS y hy
    · rw [List.mem_singleton] at hy
      rw [hy]
      exact hv

theorem finite_support_pow_coeff {h : MalcevNeumannSeries F G}
    (hh : ∀ x ∈ support h.coeff, 1 < x) (x : G) :
    (support fun k : ℕ => (h ^ k).coeff x).Finite :=
  ((finite_setOf_prod_eq hh h.isWF_support x).image List.length).subset fun k hk => by
    obtain ⟨l, ⟨hl, hlS⟩, hx⟩ := support_pow_subset h k hk
    exact ⟨l, ⟨hlS, hx⟩, hl⟩

theorem support_finsum_pow_subset (h : MalcevNeumannSeries F G) :
    support (fun x => ∑ᶠ k : ℕ, (h ^ k).coeff x) ⊆
      List.prod '' {l | ∀ y ∈ l, y ∈ support h.coeff} := by
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, (h ^ k).coeff x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (finsum_eq_zero_of_forall_eq_zero hc)
  obtain ⟨l, ⟨-, hlS⟩, hx⟩ := support_pow_subset h k hk
  exact ⟨l, hlS, hx⟩

def geometricSeries (h : MalcevNeumannSeries F G) (hh : ∀ x ∈ support h.coeff, 1 < x) :
    MalcevNeumannSeries F G :=
  ⟨fun x => ∑ᶠ k : ℕ, (h ^ k).coeff x,
    (isWF_image_prod hh h.isWF_support).mono (support_finsum_pow_subset h)⟩

variable {h : MalcevNeumannSeries F G} (hh : ∀ x ∈ support h.coeff, 1 < x)

theorem coeff_geometricSeries (x : G) :
    (geometricSeries h hh).coeff x = ∑ᶠ k : ℕ, (h ^ k).coeff x := rfl

theorem geometricSeries_eq (x : G) :
    (geometricSeries h hh).coeff x = (1 : MalcevNeumannSeries F G).coeff x +
      ∑ᶠ k : ℕ, (h ^ (k + 1)).coeff x := by
  rw [coeff_geometricSeries, finsum_nat_eq_zero_add _ (finite_support_pow_coeff hh x), pow_zero]

theorem mul_geometricSeries : h * geometricSeries h hh = geometricSeries h hh - 1 := by
  ext x
  rw [coeff_sub, geometricSeries_eq hh, add_sub_cancel_left, coeff_mul]
  simp_rw [coeff_geometricSeries, mul_finsum]
  have hY : {y | y ∈ support h.coeff ∧
      y⁻¹ * x ∈ List.prod '' {l | ∀ y ∈ l, y ∈ support h.coeff}}.Finite :=
    finite_inv_mul_mem h.isWF_support (isWF_image_prod hh h.isWF_support) x
  have hK := hY.biUnion fun y _ => finite_support_pow_coeff hh (y⁻¹ * x)
  rw [finsum_comm_of_subset _ hY hK]
  · refine finsum_congr fun k => ?_
    rw [pow_succ', coeff_mul]
  · intro y k hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    obtain ⟨l, ⟨-, hlS⟩, hl⟩ := support_pow_subset h k h2
    have hyY : y ∈ {y | y ∈ support h.coeff ∧
        y⁻¹ * x ∈ List.prod '' {l | ∀ y ∈ l, y ∈ support h.coeff}} := ⟨h1, l, hlS, hl⟩
    exact ⟨hyY, Set.mem_biUnion hyY h2⟩

theorem geometricSeries_mul : geometricSeries h hh * h = geometricSeries h hh - 1 := by
  ext x
  rw [coeff_sub, geometricSeries_eq hh, add_sub_cancel_left, coeff_mul]
  simp_rw [coeff_geometricSeries, finsum_mul]
  have hY : {y | y ∈ List.prod '' {l | ∀ y ∈ l, y ∈ support h.coeff} ∧
      y⁻¹ * x ∈ support h.coeff}.Finite :=
    finite_inv_mul_mem (isWF_image_prod hh h.isWF_support) h.isWF_support x
  have hK := hY.biUnion fun y _ => finite_support_pow_coeff hh y
  rw [finsum_comm_of_subset _ hY hK]
  · refine finsum_congr fun k => ?_
    rw [pow_succ, coeff_mul]
  · intro y k hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    obtain ⟨l, ⟨-, hlS⟩, hl⟩ := support_pow_subset h k h1
    have hyY : y ∈ {y | y ∈ List.prod '' {l | ∀ y ∈ l, y ∈ support h.coeff} ∧
        y⁻¹ * x ∈ support h.coeff} := ⟨⟨l, hlS, hl⟩, h2⟩
    exact ⟨hyY, Set.mem_biUnion hyY h1⟩

theorem one_sub_mul_geometricSeries : (1 - h) * geometricSeries h hh = 1 := by
  rw [sub_mul, one_mul, mul_geometricSeries, sub_sub_cancel]

theorem geometricSeries_mul_one_sub : geometricSeries h hh * (1 - h) = 1 := by
  rw [mul_sub, mul_one, geometricSeries_mul, sub_sub_cancel]

omit hh in
theorem exists_inverse {f : MalcevNeumannSeries F G} (hf : f ≠ 0) :
    ∃ t : MalcevNeumannSeries F G, f * t = 1 ∧ t * f = 1 ∧
      ∀ N : Subgroup G, support f.coeff ⊆ N → support t.coeff ⊆ N := by
  have hne : (support f.coeff).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty, support_eq_empty_iff] at h0
    exact hf (ext fun x => congrFun h0 x)
  obtain ⟨g₀, hg₀, hmin⟩ : ∃ g₀, f.coeff g₀ ≠ 0 ∧ ∀ y, f.coeff y ≠ 0 → g₀ ≤ y :=
    ⟨_, f.isWF_support.min_mem hne, fun y hy => not_lt.mp (f.isWF_support.not_lt_min hne hy)⟩
  have huv : single g₀⁻¹ (f.coeff g₀)⁻¹ * single g₀ (f.coeff g₀) =
      (1 : MalcevNeumannSeries F G) := by
    rw [single_mul_single, inv_mul_cancel, inv_mul_cancel₀ hg₀, one_def]
  have hvu : single g₀ (f.coeff g₀) * single g₀⁻¹ (f.coeff g₀)⁻¹ =
      (1 : MalcevNeumannSeries F G) := by
    rw [single_mul_single, mul_inv_cancel, mul_inv_cancel₀ hg₀, one_def]
  have hcoeff : ∀ x, (1 - single g₀⁻¹ (f.coeff g₀)⁻¹ * f).coeff x =
      (if x = 1 then 1 else 0) - (f.coeff g₀)⁻¹ * f.coeff (g₀ * x) := by
    intro x
    rw [coeff_sub, one_def, coeff_single, coeff_single_mul, inv_inv]
  have hfx : ∀ x, x ≠ 1 → (1 - single g₀⁻¹ (f.coeff g₀)⁻¹ * f).coeff x ≠ 0 →
      f.coeff (g₀ * x) ≠ 0 := by
    intro x hx1 hx h0
    apply hx
    rw [hcoeff, h0]
    simp [hx1]
  have hh : ∀ x ∈ support (1 - single g₀⁻¹ (f.coeff g₀)⁻¹ * f).coeff, 1 < x := by
    intro x hx
    rcases eq_or_ne x 1 with rfl | hx1
    · exfalso
      apply hx
      rw [hcoeff]
      simp [inv_mul_cancel₀ hg₀]
    · have hle := hmin _ (hfx x hx1 hx)
      have h1x : 1 ≤ x := not_lt.mp fun hlt =>
        absurd hle (not_le.mpr (by simpa using mul_lt_mul_right hlt g₀))
      exact lt_of_le_of_ne h1x (Ne.symm hx1)
  have hs1 := one_sub_mul_geometricSeries hh
  have hs2 := geometricSeries_mul_one_sub hh
  rw [sub_sub_cancel] at hs1 hs2
  refine ⟨geometricSeries _ hh * single g₀⁻¹ (f.coeff g₀)⁻¹, ?_, ?_, ?_⟩
  · have hfs : f * geometricSeries _ hh = single g₀ (f.coeff g₀) := by
      calc f * geometricSeries _ hh
          = (single g₀ (f.coeff g₀) * single g₀⁻¹ (f.coeff g₀)⁻¹) *
              (f * geometricSeries _ hh) := by rw [hvu, one_mul]
        _ = single g₀ (f.coeff g₀) *
              ((single g₀⁻¹ (f.coeff g₀)⁻¹ * f) * geometricSeries _ hh) := by
            simp only [mul_assoc]
        _ = single g₀ (f.coeff g₀) := by rw [hs1, mul_one]
    rw [← mul_assoc, hfs, hvu]
  · rw [mul_assoc, hs2]
  · intro N hN
    have hhN : ∀ y ∈ support (1 - single g₀⁻¹ (f.coeff g₀)⁻¹ * f).coeff, y ∈ N := by
      intro y hy
      rcases eq_or_ne y 1 with rfl | hy1
      · exact N.one_mem
      · have := N.mul_mem (N.inv_mem (hN hg₀)) (hN (hfx y hy1 hy))
        simpa using this
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset _ _ hx
    refine N.mul_mem ?_ ?_
    · obtain ⟨l, hl, rfl⟩ := support_finsum_pow_subset _ ha
      exact N.list_prod_mem fun y hy => hhN y (hl y hy)
    · rw [mem_support, coeff_single] at hb
      split_ifs at hb with hb'
      · rw [hb']
        exact N.inv_mem (hN hg₀)
      · exact absurd rfl hb

omit hh in
theorem isUnit_or_eq_zero (f : MalcevNeumannSeries F G) : IsUnit f ∨ f = 0 := by
  by_cases hf : f = 0
  · exact Or.inr hf
  · obtain ⟨t, h1, h2, -⟩ := exists_inverse hf
    exact Or.inl ⟨⟨f, t, h1, h2⟩, rfl⟩

instance : DivisionRing (MalcevNeumannSeries F G) :=
  DivisionRing.ofIsUnitOrEqZero isUnit_or_eq_zero

omit hh in
theorem support_inv_subset (f : MalcevNeumannSeries F G) (N : Subgroup G)
    (hN : support f.coeff ⊆ N) : support f⁻¹.coeff ⊆ N := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
    intro x hx
    exact absurd (coeff_zero x) hx
  · obtain ⟨t, h1, -, ht⟩ := exists_inverse hf
    rw [inv_eq_of_mul_eq_one_right h1]
    exact ht N hN

end MalcevNeumannSeries

end

end B0171
