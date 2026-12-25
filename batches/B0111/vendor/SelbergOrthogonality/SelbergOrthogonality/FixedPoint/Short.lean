module

public import SelbergDefinitions.FixedPoint.Short
public import SelbergOrthogonality.FixedPoint.Composite

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

theorem short_cover {X H Y : ℝ} {k : ℕ} (hY : 0 < Y) (hk : (k : ℝ) * Y = H) (f : ℕ → ℝ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < X + H) (B : ℝ)
    (hB : ∀ j < k, ∀ T ⊆ S, (∀ n ∈ T, X + j * Y ≤ n ∧ (n : ℝ) < X + j * Y + Y) →
      ∑ n ∈ T, f n ≤ B) :
    ∑ n ∈ S, f n ≤ k * B := by
  let g : ℕ → ℕ := fun n => ⌊((n : ℝ) - X) / Y⌋₊
  have hmaps : ∀ n ∈ S, g n ∈ range k := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    rw [Finset.mem_range]
    have hlt : ((n : ℝ) - X) / Y < k := by
      rw [div_lt_iff₀ hY]
      linarith
    exact (Nat.floor_lt (div_nonneg (by linarith) hY.le)).mpr hlt
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ j ∈ range k, ∑ n ∈ S with g n = j, f n ≤ ∑ j ∈ range k, B := by
        apply Finset.sum_le_sum
        intro j hj
        apply hB j (Finset.mem_range.mp hj) _ (Finset.filter_subset _ _)
        intro n hn
        obtain ⟨hnS, hgn⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1, _⟩ := hS n hnS
        have h0 : 0 ≤ ((n : ℝ) - X) / Y := div_nonneg (by linarith) hY.le
        have hfl := Nat.floor_le h0
        have hfl2 := Nat.lt_floor_add_one (((n : ℝ) - X) / Y)
        change ⌊((n : ℝ) - X) / Y⌋₊ = j at hgn
        rw [hgn] at hfl hfl2
        rw [le_div_iff₀ hY] at hfl
        rw [div_lt_iff₀ hY] at hfl2
        constructor <;> nlinarith
    _ = k * B := by simp

theorem maj_nonneg {C C0 θ : ℝ} {L : ℕ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ maj C C0 θ L n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mstar_nonneg hC n)

theorem short_mass {C C0 θ κ c : ℝ} (hC : 1 ≤ C) (hC0 : 0 ≤ C0) (hθ : 0 ≤ θ) (hθκ : θ < κ)
    (hκ : κ < 1 / 1500) (hc : 1 ≤ c) :
    ∀ δ : ℝ, 0 < δ → ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ X H : ℝ, (L : ℝ) ≤ X →
      X ^ (0.3 : ℝ) / c ≤ H → H ≤ X → ∀ S : Finset ℕ,
      (∀ n ∈ S, X ≤ n ∧ (n : ℝ) < X + H ∧ ¬ n.Prime) →
      ∑ n ∈ S, maj C C0 θ L n ≤ δ * X ^ (-θ) * H / log X ^ 4 := by
  intro δ hδ
  obtain ⟨L1, hL1⟩ := composite_mass hC hC0 hθκ (hθ.trans hθκ.le) hκ
    (show (1 : ℝ) ≤ 4 * c by linarith) δ hδ
  refine ⟨max L1 2, le_max_right _ _, fun L hL X H hX hH1 hH2 S hS => ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (le_max_right L1 2).trans hL
  have hX2 : 2 ≤ X := hL2.trans hX
  have hX0 : 0 < X := by linarith
  have hlX : 0 < log X := Real.log_pos (by linarith)
  have hX3 : 0 < X ^ (0.3 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hc0 : 0 < c := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (div_pos hX3 hc0) hH1
  set k : ℕ := ⌈H / X ^ (0.3 : ℝ)⌉₊ with hkdef
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    rw [hkdef]
    exact (Nat.ceil_pos.mpr (div_pos hH0 hX3)).ne')
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set Y : ℝ := H / k with hYdef
  have hY0 : 0 < Y := div_pos hH0 hk0
  have hkY : (k : ℝ) * Y = H := by rw [hYdef]; field_simp
  have hYup : Y ≤ X ^ (0.3 : ℝ) := by
    rw [hYdef, div_le_iff₀ hk0]
    have := Nat.le_ceil (H / X ^ (0.3 : ℝ))
    rw [← hkdef, div_le_iff₀ hX3] at this
    linarith
  have hYlow : X ^ (0.3 : ℝ) / (2 * c) ≤ Y := by
    by_cases hHX : X ^ (0.3 : ℝ) ≤ H
    · have hk2 : (k : ℝ) ≤ 2 * H / X ^ (0.3 : ℝ) := by
        have h1 := (Nat.ceil_lt_add_one (div_nonneg hH0.le hX3.le)).le
        rw [← hkdef] at h1
        have h2 : 1 ≤ H / X ^ (0.3 : ℝ) := by rw [le_div_iff₀ hX3]; linarith
        have : H / X ^ (0.3 : ℝ) + 1 ≤ 2 * H / X ^ (0.3 : ℝ) := by
          rw [mul_div_assoc]
          linarith
        linarith
      rw [hYdef, div_le_div_iff₀ (by positivity) hk0]
      rw [le_div_iff₀ hX3] at hk2
      nlinarith
    · have hk' : k = 1 := by
        rw [hkdef, Nat.ceil_eq_iff (by norm_num)]
        constructor
        · simp only [Nat.sub_self, Nat.cast_zero]
          exact div_pos hH0 hX3
        · simp only [Nat.cast_one]
          rw [div_le_one hX3]
          linarith
      have hY : Y = H := by rw [hYdef, hk', Nat.cast_one, div_one]
      rw [hY]
      calc X ^ (0.3 : ℝ) / (2 * c) ≤ X ^ (0.3 : ℝ) / c :=
            div_le_div_of_nonneg_left hX3.le hc0 (by linarith)
        _ ≤ H := hH1
  have hbound : ∀ j < k, ∀ T ⊆ S, (∀ n ∈ T, X + j * Y ≤ n ∧ (n : ℝ) < X + j * Y + Y) →
      ∑ n ∈ T, maj C C0 θ L n ≤ X ^ (-θ) * (δ * Y / log X ^ 4) := by
    intro j hj T hT hTn
    set x : ℝ := X + j * Y with hxdef
    have hjY : (j : ℝ) * Y ≤ H := by
      rw [← hkY]
      have : (j : ℝ) ≤ k := by exact_mod_cast hj.le
      exact mul_le_mul_of_nonneg_right this hY0.le
    have hxX : X ≤ x := by
      have : 0 ≤ (j : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0.le
      linarith
    have hx2X : x ≤ 2 * X := by linarith
    have hx0 : 0 < x := by linarith
    have hx3 : X ^ (0.3 : ℝ) ≤ x ^ (0.3 : ℝ) := Real.rpow_le_rpow hX0.le hxX (by norm_num)
    have hx3' : x ^ (0.3 : ℝ) ≤ 2 * X ^ (0.3 : ℝ) := by
      calc x ^ (0.3 : ℝ) ≤ (2 * X) ^ (0.3 : ℝ) := Real.rpow_le_rpow hx0.le hx2X (by norm_num)
        _ = 2 ^ (0.3 : ℝ) * X ^ (0.3 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
        _ ≤ 2 * X ^ (0.3 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (0.3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hYx1 : x ^ (0.3 : ℝ) / (4 * c) ≤ Y := by
      calc x ^ (0.3 : ℝ) / (4 * c) ≤ (2 * X ^ (0.3 : ℝ)) / (4 * c) :=
            div_le_div_of_nonneg_right hx3' (by positivity)
        _ = X ^ (0.3 : ℝ) / (2 * c) := by field_simp; ring
        _ ≤ Y := hYlow
    have hYx2 : Y ≤ 4 * c * x ^ (0.3 : ℝ) := by
      have : x ^ (0.3 : ℝ) ≤ 4 * c * x ^ (0.3 : ℝ) := by
        have h0 : 0 ≤ x ^ (0.3 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
        nlinarith
      linarith
    have hLx : (L : ℝ) / 2 ≤ x := by linarith
    have hT' : ∀ n ∈ T, x ≤ n ∧ (n : ℝ) < x + Y ∧ ¬ n.Prime := by
      intro n hn
      exact ⟨(hTn n hn).1, (hTn n hn).2, (hS n (hT hn)).2.2⟩
    have hm := hL1 L ((le_max_left L1 2).trans hL) x Y hLx hYx1 hYx2 T hT'
    have hlx : log X ≤ log x := Real.log_le_log hX0 hxX
    have hl4 : log X ^ 4 ≤ log x ^ 4 := pow_le_pow_left₀ hlX.le hlx 4
    have hm' : ∑ n ∈ T, mstar C C0 θ L n ≤ δ * Y / log X ^ 4 :=
      hm.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl4)
    calc ∑ n ∈ T, maj C C0 θ L n ≤ ∑ n ∈ T, X ^ (-θ) * mstar C C0 θ L n := by
          apply Finset.sum_le_sum
          intro n hn
          unfold maj
          apply mul_le_mul_of_nonneg_right _ (mstar_nonneg (by linarith) n)
          exact Real.rpow_le_rpow_of_nonpos hX0 (hS n (hT hn)).1 (by linarith)
      _ = X ^ (-θ) * ∑ n ∈ T, mstar C C0 θ L n := by rw [Finset.mul_sum]
      _ ≤ X ^ (-θ) * (δ * Y / log X ^ 4) :=
          mul_le_mul_of_nonneg_left hm' (Real.rpow_pos_of_pos hX0 _).le
  have hS' : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < X + H := fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩
  have h := short_cover hY0 hkY (maj C C0 θ L) S hS' _ hbound
  calc ∑ n ∈ S, maj C C0 θ L n ≤ k * (X ^ (-θ) * (δ * Y / log X ^ 4)) := h
    _ = δ * X ^ (-θ) * ((k : ℝ) * Y) / log X ^ 4 := by ring
    _ = δ * X ^ (-θ) * H / log X ^ 4 := by rw [hkY]

end Selberg.FixedPoint
