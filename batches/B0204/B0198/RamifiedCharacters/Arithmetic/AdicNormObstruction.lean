module

public import B0198.RamifiedCharacters.Defs
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.Topology.Algebra.Valued.ValuationTopology

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero

variable {F : Type} [Field F] [NumberField F] (p : PrimeIdeal F)

theorem residue_square_of_approximation (a : 𝓞 F) (x : F)
    (h : p.valuation F (x ^ 2 - a.val) < 1) :
    IsSquare (Ideal.Quotient.mk p.asIdeal a) := by
  let v := p.valuation F
  have ha : v a.val ≤ 1 := p.valuation_le_one a
  have hx : v x ≤ 1 := by
    have e : v (x ^ 2) ≤ 1 := by
      simpa using (v.map_add _ _).trans (max_le h.le ha)
    rw [map_pow, sq_le_one_iff₀ zero_le] at e
    exact e
  obtain ⟨b, hb⟩ := p.exists_valuation_sub_lt_of_integer hx 1
  change v (b.val - x) < 1 at hb
  have hs : v (b.val + x) ≤ 1 := (v.map_add _ _).trans (max_le (p.valuation_le_one b) hx)
  have he : v (b.val ^ 2 - x ^ 2) < 1 := by
    rw [sq_sub_sq, map_mul]
    exact (mul_le_of_le_one_left zero_le hs).trans_lt hb
  have hm : b ^ 2 - a ∈ p.asIdeal := by
    rw [← p.valuation_lt_one_iff_mem (K := F)]
    change v (algebraMap (𝓞 F) F (b ^ 2 - a)) < 1
    rw [map_sub, map_pow]
    simpa using v.map_add_lt he h
  refine ⟨Ideal.Quotient.mk p.asIdeal b, ?_⟩
  rw [← map_mul, ← sq, eq_comm, Ideal.Quotient.eq]
  exact hm

theorem adic_residue_square (a : 𝓞 F) (x : p.adicCompletion F)
    (h : Valued.v (x ^ 2 - algebraMap F (p.adicCompletion F) a.val) < 1) :
    IsSquare (Ideal.Quotient.mk p.asIdeal a) := by
  let K := p.adicCompletion F
  let i := algebraMap F K
  let U := {t : K | Valued.v (t ^ 2 - i a.val) < 1}
  have op : IsOpen U := by
    have ho : IsOpen {t : K | Valued.v t < 1} := by
      simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball K 1
    exact ho.preimage ((continuous_id.pow 2).sub continuous_const)
  obtain ⟨y, hy⟩ := (p.denseRange_algebraMap F).exists_mem_open op ⟨x, h⟩
  apply residue_square_of_approximation p a y
  change Valued.v ((i y) ^ 2 - i a.val) < 1 at hy
  rw [← map_pow, ← map_sub] at hy
  exact (p.valuedAdicCompletion_eq_valuation' (y ^ 2 - a.val)) ▸ hy

theorem adic_norm_obstruction : Statements.AdicNormObstruction := by
  intro F _ _ p a π ns hp K x y eq
  let v : Valuation K ℤᵐ⁰ := Valued.v
  let i := algebraMap F K
  have hv : v (i π) = exp (-1 : ℤ) := (p.valuedAdicCompletion_eq_valuation' π).trans hp
  have ha : v (i a.val) ≤ 1 :=
    (p.valuedAdicCompletion_eq_valuation' a.val).le.trans (p.valuation_le_one a)
  rcases lt_or_ge (v y) 1 with hy | hy
  · have small : v y ^ 2 < exp (-1 : ℤ) := by
      by_cases h : v y = 0
      · rw [h, zero_pow (by decide)]
        exact exp_pos
      rw [← exp_log h, sq, ← exp_add, exp_lt_exp]
      rw [← exp_log h, exp_lt_one_iff] at hy
      omega
    have hy' : v (i a.val * y ^ 2) < v (i π) := by
      rw [map_mul, map_pow, hv]
      exact (mul_le_of_le_one_left zero_le ha).trans_lt small
    have hx : v x ^ 2 = exp (-1 : ℤ) := by
      rw [← map_pow, sub_eq_iff_eq_add.mp eq]
      exact (v.map_add_eq_of_lt_left hy').trans hv
    have hn : v x ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide)] at hx
      exact exp_ne_zero hx.symm
    rw [← exp_log hn, sq, ← exp_add, exp_inj] at hx
    omega
  have ny : y ≠ 0 := by
    intro e
    rw [e, map_zero] at hy
    exact zero_lt_one.not_ge hy
  apply ns
  apply adic_residue_square p a (x / y)
  have e : (x / y) ^ 2 - i a.val = i π / y ^ 2 := by
    rw [div_pow, ← show x ^ 2 - i a.val * y ^ 2 = i π from eq, sub_div,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 ny)]
  change v ((x / y) ^ 2 - i a.val) < 1
  rw [e, map_div₀, map_pow, hv]
  rw [div_eq_mul_inv]
  exact (mul_le_of_le_one_right zero_le (inv_le_one_of_one_le₀ (one_le_pow₀ hy))).trans_lt
    (exp_lt_one_iff.mpr (by decide))

end B0198.RamifiedCharacters
