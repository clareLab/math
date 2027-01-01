module

public import B0206.Defs.Couple
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

namespace B0206.Dual

open B0206

noncomputable section

variable {E E' : Type*} [AddCommGroup E] [AddCommGroup E']

theorem kFun_nonneg {A B : E → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) {t : ℝ}
    (ht : 0 ≤ t) (x : E) : 0 ≤ kFun A B t x :=
  le_ciInf fun g => add_nonneg (hA g) (mul_nonneg ht (hB _))

theorem kFun_le {A B : E → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) {t : ℝ} (ht : 0 ≤ t)
    (x g : E) : kFun A B t x ≤ A g + t * B (x - g) :=
  ciInf_le ⟨0, by
    rintro _ ⟨g', rfl⟩
    exact add_nonneg (hA g') (mul_nonneg ht (hB _))⟩ g

theorem kNorm_nonneg {A B : E → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (p : ℝ) (x : E) :
    0 ≤ kNorm A B p x :=
  Real.rpow_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg (mul_nonneg
    (Real.rpow_nonneg zero_le_two _) (kFun_nonneg hA hB (Real.rpow_nonneg zero_le_two _) x)) _) _

theorem kFun_map_le [Module ℝ E] [Module ℝ E'] {A B : E → ℝ} {A' B' : E' → ℝ}
    (hA' : ∀ x, 0 ≤ A' x) (hB' : ∀ x, 0 ≤ B' x)
    (L : E →ₗ[ℝ] E') {c : ℝ} (hc : 0 < c)
    (hAL : ∀ y, A' (L y) ≤ c * A y) (hBL : ∀ y, B' (L y) ≤ c * B y) {t : ℝ} (ht : 0 ≤ t)
    (x : E) : kFun A' B' t (L x) ≤ c * kFun A B t x := by
  have key : ∀ g, kFun A' B' t (L x) ≤ c * (A g + t * B (x - g)) := by
    intro g
    refine (kFun_le hA' hB' ht (L x) (L g)).trans ?_
    rw [← map_sub]
    have h1 := hAL g
    have h2 := mul_le_mul_of_nonneg_left (hBL (x - g)) ht
    nlinarith
  rw [← div_le_iff₀' hc]
  exact le_ciInf fun g => (div_le_iff₀' hc).2 (key g)

theorem kNorm_le_of_kFun_le {A B : E → ℝ} {A' B' : E' → ℝ} {p : ℝ} (hp : 0 < p) {c : ℝ}
    (hc : 0 ≤ c) (x : E) (x' : E') (h0 : ∀ j : ℤ, 0 ≤ kFun A B ((2 : ℝ) ^ (j : ℝ)) x)
    (h0' : ∀ j : ℤ, 0 ≤ kFun A' B' ((2 : ℝ) ^ (j : ℝ)) x')
    (h1 : ∀ j : ℤ, kFun A' B' ((2 : ℝ) ^ (j : ℝ)) x' ≤ c * kFun A B ((2 : ℝ) ^ (j : ℝ)) x)
    (hsum : Summable fun j : ℤ =>
      ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) x) ^ p) :
    kNorm A' B' p x' ≤ c * kNorm A B p x := by
  unfold kNorm
  set a : ℤ → ℝ := fun j => (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p))
  have ha : ∀ j, 0 ≤ a j := fun j => Real.rpow_nonneg zero_le_two _
  have hle : ∀ j : ℤ, (a j * kFun A' B' ((2 : ℝ) ^ (j : ℝ)) x') ^ p ≤
      c ^ p * (a j * kFun A B ((2 : ℝ) ^ (j : ℝ)) x) ^ p := by
    intro j
    rw [← Real.mul_rpow hc (mul_nonneg (ha j) (h0 j))]
    refine Real.rpow_le_rpow (mul_nonneg (ha j) (h0' j)) ?_ hp.le
    nlinarith [mul_le_mul_of_nonneg_left (h1 j) (ha j)]
  have hnn : ∀ j : ℤ, 0 ≤ (a j * kFun A' B' ((2 : ℝ) ^ (j : ℝ)) x') ^ p :=
    fun j => Real.rpow_nonneg (mul_nonneg (ha j) (h0' j)) _
  have hsum' : Summable fun j : ℤ => (a j * kFun A' B' ((2 : ℝ) ^ (j : ℝ)) x') ^ p :=
    Summable.of_nonneg_of_le hnn hle (hsum.mul_left _)
  have hS : 0 ≤ ∑' j : ℤ, (a j * kFun A B ((2 : ℝ) ^ (j : ℝ)) x) ^ p :=
    tsum_nonneg fun j => Real.rpow_nonneg (mul_nonneg (ha j) (h0 j)) _
  calc (∑' j : ℤ, (a j * kFun A' B' ((2 : ℝ) ^ (j : ℝ)) x') ^ p) ^ (1 / p)
      ≤ (c ^ p * ∑' j : ℤ, (a j * kFun A B ((2 : ℝ) ^ (j : ℝ)) x) ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (tsum_nonneg hnn) ?_ (one_div_nonneg.2 hp.le)
        rw [← tsum_mul_left]
        exact hsum'.tsum_le_tsum hle (hsum.mul_left _)
    _ = c * (∑' j : ℤ, (a j * kFun A B ((2 : ℝ) ^ (j : ℝ)) x) ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) hS, one_div, Real.rpow_rpow_inv hc hp.ne']

end

end B0206.Dual
