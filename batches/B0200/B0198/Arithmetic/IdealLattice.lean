module

public import B0198.Arithmetic.Defs
public import Mathlib.NumberTheory.NumberField.DedekindZeta

public section

namespace B0198.Arithmetic

open NumberField Filter
open scoped Topology Classical

variable {K : Type*} [Field K] [NumberField K]

theorem idealNorm_pos (I : IntegralIdeal K) : 0 < idealNorm I :=
  Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)

theorem one_le_idealNorm (I : IntegralIdeal K) : 1 ≤ idealNorm I := by
  unfold idealNorm
  exact_mod_cast (show 1 ≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)

theorem idealNorm_mul (I J : IntegralIdeal K) :
    idealNorm (I * J) = idealNorm I * idealNorm J := by
  simp only [idealNorm, Submonoid.coe_mul, map_mul, Nat.cast_mul]

theorem mem_idealsUpTo {Y : ℝ} (hY : 0 ≤ Y) (I : IntegralIdeal K) :
    I ∈ idealsUpTo K Y ↔ idealNorm I ≤ Y := by
  simp only [idealsUpTo, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.le_floor_iff hY,
    idealNorm]

theorem mem_primesUpTo {Y : ℝ} (hY : 0 ≤ Y) (p : PrimeIdeal K) :
    p ∈ primesUpTo K Y ↔ primeNorm p ≤ Y := by
  simp only [primesUpTo, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.le_floor_iff hY,
    primeNorm]

open NumberField.mixedEmbedding NumberField.InfinitePlace in
theorem covolume_residue_lattice (I m : IntegralIdeal K) :
    ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K (m * I))) / idealNorm I =
      idealNorm m * (2⁻¹ : ℝ) ^ nrComplexPlaces K * Real.sqrt (absoluteDiscriminant K) := by
  rw [covolume_idealLattice, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast]
  change idealNorm (m * I) * _ * _ / _ = _
  rw [idealNorm_mul, div_eq_iff (idealNorm_pos I).ne']
  unfold absoluteDiscriminant
  ring

theorem idealCount_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun Y : ℝ => ((idealsUpTo K Y).card : ℝ) / Y) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  apply (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  have he : {I : IntegralIdeal K | idealNorm I ≤ Y} = ↑(idealsUpTo K Y) := by
    ext I
    exact (mem_idealsUpTo hY I).symm
  have hc := congrArg Set.ncard he
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at hc
  change (Nat.card {I : IntegralIdeal K // idealNorm I ≤ Y} : ℝ) / Y = _
  exact congrArg (fun n : ℕ => (n : ℝ) / Y) hc

end B0198.Arithmetic
