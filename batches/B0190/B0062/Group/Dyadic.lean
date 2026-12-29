module

public import B0062.Statements.Main
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0062

open Statements Matrix

noncomputable section

theorem half_add_half : half + half = 1 := by
  rw [← two_mul, two_mul_half]

theorem coe_half : (half : ℚ) = 2⁻¹ := rfl

theorem exists_two_pow_mul_eq_int {x : ℚ} (hx : x ∈ dyadic) :
    ∃ (k : ℕ) (m : ℤ), (2 : ℚ) ^ k * x = m := by
  have hx' : x ∈ Subring.closure ({(2 : ℚ)⁻¹} : Set ℚ) := hx
  clear hx
  induction hx' using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨1, 1, by rw [hx]; norm_num⟩
  | zero => exact ⟨0, 0, by norm_num⟩
  | one => exact ⟨0, 1, by norm_num⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, m, hk⟩ := hx
    obtain ⟨l, n, hl⟩ := hy
    refine ⟨k + l, 2 ^ l * m + 2 ^ k * n, ?_⟩
    push_cast
    rw [← hk, ← hl]
    ring
  | neg x _ hx =>
    obtain ⟨k, m, hk⟩ := hx
    refine ⟨k, -m, ?_⟩
    push_cast
    rw [← hk]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨k, m, hk⟩ := hx
    obtain ⟨l, n, hl⟩ := hy
    refine ⟨k + l, m * n, ?_⟩
    push_cast
    rw [← hk, ← hl]
    ring

theorem exists_eq_intCast_mul_half_pow (x : D) : ∃ (k : ℕ) (m : ℤ), x = m * half ^ k := by
  obtain ⟨k, m, h⟩ := exists_two_pow_mul_eq_int x.2
  have hx : (x : ℚ) = m / 2 ^ k := by
    rw [← h]
    field_simp
  refine ⟨k, m, Subtype.ext ?_⟩
  rw [Subring.coe_mul, Subring.coe_intCast, Subring.coe_pow, coe_half, hx, div_eq_mul_inv, inv_pow]

theorem mk_eq_zero_iff (w : Fin 3 → D) :
    ((w : Fin 3 → D) : Z) = 0 ↔ w 1 = 0 ∧ w 2 = 0 ∧ ∃ n : ℤ, (w 0 : ℚ) = n := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨by simp [e₀], by simp [e₀], n, ?_⟩
    simp [e₀]
  · rintro ⟨h1, h2, n, hn⟩
    refine ⟨n, funext fun i => ?_⟩
    fin_cases i
    · apply Subtype.ext
      simp [e₀, hn]
    · simp [e₀, h1]
    · simp [e₀, h2]

def a₀ : Z := ((Pi.single 1 1 : Fin 3 → D) : Z)

def b₀ : Z := ((Pi.single 2 1 : Fin 3 → D) : Z)

def j₀ : Z := ((half • e₀ : Fin 3 → D) : Z)

theorem j₀_ne_zero : j₀ ≠ 0 := by
  intro h
  rw [j₀, mk_eq_zero_iff] at h
  obtain ⟨-, -, n, hn⟩ := h
  have h2 : (2 : ℚ)⁻¹ = n := by simpa [e₀, coe_half] using hn
  have h3 : (1 : ℚ) = 2 * n := by
    rw [← h2]
    norm_num
  have h4 : (1 : ℤ) = 2 * n := by exact_mod_cast h3
  omega

theorem j₀_add_j₀ : j₀ + j₀ = 0 := by
  rw [j₀, ← QuotientAddGroup.mk_add, ← add_smul, half_add_half, one_smul,
    QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples e₀

theorem zsmul_a₀_eq_zero {n : ℤ} (h : n • a₀ = 0) : n = 0 := by
  rw [a₀, ← QuotientAddGroup.mk_zsmul, mk_eq_zero_iff] at h
  have h1 : (((n • (Pi.single 1 1 : Fin 3 → D)) 1 : D) : ℚ) = 0 := by
    rw [h.1]
    rfl
  simp at h1
  exact h1

theorem mA_zero_e₁ : mA 0 *ᵥ Pi.single 1 1 = Pi.single 1 1 - Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp [mA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mA_zero_e₂ : mA 0 *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp [mA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mA_one_e₂ : mA 1 *ᵥ Pi.single 2 1 = Pi.single 2 1 - Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [mA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mA_one_e₁ : mA 1 *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [mA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mA_two_e₁ : mA 2 *ᵥ Pi.single 1 1 = half • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [mA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mA_two_e₂ : mA 2 *ᵥ Pi.single 2 1 = (2 : D) • Pi.single 2 1 := by
  ext i
  fin_cases i <;> simp [mA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mA_three_e₁ : mA 3 *ᵥ Pi.single 1 1 = half • e₀ + Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [mA, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem zmap_zero_a₀ : zmap (mA 0) (mA_e₀ 0) a₀ = a₀ - b₀ := by
  rw [a₀, b₀, zmap_mk, mA_zero_e₁, QuotientAddGroup.mk_sub]

theorem zmap_zero_b₀ : zmap (mA 0) (mA_e₀ 0) b₀ = b₀ := by
  rw [b₀, zmap_mk, mA_zero_e₂]

theorem zmap_one_b₀ : zmap (mA 1) (mA_e₀ 1) b₀ = b₀ - a₀ := by
  rw [a₀, b₀, zmap_mk, mA_one_e₂, QuotientAddGroup.mk_sub]

theorem zmap_one_a₀ : zmap (mA 1) (mA_e₀ 1) a₀ = a₀ := by
  rw [a₀, zmap_mk, mA_one_e₁]

theorem zmap_two_a₀ : zmap (mA 2) (mA_e₀ 2) (a₀ + a₀) = a₀ := by
  rw [a₀, ← QuotientAddGroup.mk_add, zmap_mk, Matrix.mulVec_add, mA_two_e₁, ← add_smul,
    half_add_half, one_smul]

theorem zmap_two_b₀ : zmap (mA 2) (mA_e₀ 2) b₀ = b₀ + b₀ := by
  rw [b₀, ← QuotientAddGroup.mk_add, zmap_mk, mA_two_e₂, two_smul]

theorem zmap_three_a₀ : zmap (mA 3) (mA_e₀ 3) a₀ = j₀ + a₀ := by
  rw [a₀, j₀, ← QuotientAddGroup.mk_add, zmap_mk, mA_three_e₁]

end

end B0062
