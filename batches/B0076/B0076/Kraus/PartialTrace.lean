module

public import B0076.Kraus.Separable

@[expose] public section

namespace B0076

open Matrix Finset
open scoped Kronecker ComplexOrder
open B0059

variable {A B : Type}

def partialTraceRight [Fintype B] (M : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun x y => ∑ z, M (x, z) (y, z)

theorem partialTraceRight_kronecker [Fintype B] (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTraceRight (X ⊗ₖ Y) = trace Y • X := by
  ext x y
  simp only [partialTraceRight, of_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, trace,
    diag_apply]
  rw [← Finset.mul_sum, mul_comm]

theorem partialTraceRight_one [DecidableEq A] [Fintype B] [DecidableEq B] :
    partialTraceRight (1 : Matrix (A × B) (A × B) ℂ) =
      ((Fintype.card B : ℝ) : ℂ) • (1 : Matrix A A ℂ) := by
  rw [← one_kronecker_one, partialTraceRight_kronecker, trace_one, Complex.ofReal_natCast]

theorem partialTraceRight_sum [Fintype B] {ι : Type} (s : Finset ι)
    (M : ι → Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (∑ i ∈ s, M i) = ∑ i ∈ s, partialTraceRight (M i) := by
  ext x y
  simp only [partialTraceRight, of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem hasSum_partialTraceRight [Fintype B] {f : ℕ → Matrix (A × B) (A × B) ℂ}
    {M : Matrix (A × B) (A × B) ℂ} (h : HasSum f M) :
    HasSum (fun i => partialTraceRight (f i)) (partialTraceRight M) :=
  Pi.hasSum.mpr fun x => Pi.hasSum.mpr fun y => by
    simp only [partialTraceRight, of_apply]
    exact hasSum_sum fun z _ => hasSum_apply h (x, z) (y, z)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {A' B' : Type} [Fintype A']
  [Fintype B']

omit [Fintype A] in
theorem posSemidef_sub_sum_weighted_gram_left {r : ℕ} {P : ℕ → Fin r → Matrix A' A ℂ}
    {Q : ℕ → Fin r → Matrix B' B ℂ}
    (h1 : HasSum (fun i => ∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) 1) (N₀ : ℕ) :
    (((Fintype.card B : ℝ) : ℂ) • (1 : Matrix A A ℂ) - ∑ i ∈ range N₀, ∑ l,
      (((trace ((Q i l)ᴴ * Q i l)).re : ℝ) : ℂ) • ((P i l)ᴴ * P i l)).PosSemidef := by
  have h := hasSum_partialTraceRight h1
  have e : ∀ i, partialTraceRight (∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) =
      ∑ l, (((trace ((Q i l)ᴴ * Q i l)).re : ℝ) : ℂ) • ((P i l)ᴴ * P i l) := by
    intro i
    rw [partialTraceRight_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [partialTraceRight_kronecker, ← trace_gram_eq_ofReal]
  simp only [e, partialTraceRight_one] at h
  refine PosSemidef.of_hasSum ((hasSum_nat_add_iff' N₀).mpr h) fun i => ?_
  exact posSemidef_sum _ fun l _ => (posSemidef_conjTranspose_mul_self _).smul
    (Complex.zero_le_real.mpr (trace_gram_re_nonneg _))

omit [Fintype B] in
theorem posSemidef_sub_sum_weighted_gram_right {r : ℕ} {P : ℕ → Fin r → Matrix A' A ℂ}
    {Q : ℕ → Fin r → Matrix B' B ℂ}
    (h1 : HasSum (fun i => ∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) 1) (N₀ : ℕ) :
    (((Fintype.card A : ℝ) : ℂ) • (1 : Matrix B B ℂ) - ∑ i ∈ range N₀, ∑ l,
      (((trace ((P i l)ᴴ * P i l)).re : ℝ) : ℂ) • ((Q i l)ᴴ * Q i l)).PosSemidef := by
  refine posSemidef_sub_sum_weighted_gram_left (P := Q) (Q := P)
    (Pi.hasSum.mpr fun x => Pi.hasSum.mpr fun y => ?_) N₀
  convert hasSum_apply h1 x.swap y.swap using 1
  · funext i
    simp only [Matrix.sum_apply, kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]
  · by_cases h : x = y <;> simp [Matrix.one_apply, h]

end B0076
