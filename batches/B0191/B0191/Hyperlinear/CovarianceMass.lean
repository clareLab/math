module

public import B0191.Hyperlinear.FamilyComplement

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

theorem invariant_extend :
    U.PreservesFamily H (fun n => extendedFamily (M.X n)) := by
  intro a ha
  have ht := ((M.invariant a ha).pow 2).const_mul 5
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  have hh := ht.sqrt
  rw [Real.sqrt_zero] at hh
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => Real.le_sqrt_of_sq_le (familyDisplacement_extend (M.contractive n)
      (U.unitary n a))) hh

theorem complement_sq :
    Tendsto (fun n => ‖matrixVector (familyComplement (M.X n))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := M.maximal _ _ (fun n => (M.contractive n).extend (M.symmetric n))
    M.invariant_extend (ε / 2) (by positivity)
  filter_upwards [ht] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  have he := (familyFunctional_extend (M.R n) (M.X n)).trans hn
  exact (le_of_add_le_add_left he).trans_lt (half_lt_self hε)

theorem complement :
    Tendsto (fun n => ‖matrixVector (familyComplement (M.X n))‖)
      (hyperfilter ℕ) (𝓝 0) := by
  have ht := M.complement_sq.sqrt
  rw [Real.sqrt_zero] at ht
  exact ht.congr (fun _ => Real.sqrt_sq (norm_nonneg _))

theorem mass_difference (n : ℕ) :
    1 - ‖familyVector (M.X n)‖ ^ 2 = normalizedTrace (familyComplement (M.X n)) := by
  rw [familyComplement, normalizedTrace_sub, normalizedTrace_one (U.positive n),
    familyPairing, normalizedTrace_finset_sum, familyVector_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normalizedTrace_mul_comm, normalizedTrace_star_mul]

theorem mass :
    Tendsto (fun n => ‖familyVector (M.X n)‖ ^ 2) (hyperfilter ℕ) (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - ‖familyVector (M.X n)‖ ^ 2) (hyperfilter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr ?_) (fun n => ?_) M.complement
    · simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _)
        ((M.contractive n).norm_le (U.positive n)) 2
    · let A := familyComplement (M.X n)
      have hh := RCLike.re_le_norm (inner ℂ (matrixVector (1 : ComplexMatrix (U.size n)))
        (matrixVector A))
      have hu := hh.trans (norm_inner_le_norm _ _)
      rw [matrixVector_inner, star_one, one_mul,
        show ‖matrixVector (1 : ComplexMatrix (U.size n))‖ = 1 from
          matrixVector_unitary_norm (U.positive n) 1, one_mul, RCLike.re_to_complex] at hu
      rw [M.mass_difference]
      simpa [A, normalizedTrace] using hu
  simpa only [sub_zero, sub_sub_cancel] using ht.const_sub 1

theorem trace_limit :
    Tendsto (fun n => (familyCovariance (M.X n)).trace.re / U.size n)
      (hyperfilter ℕ) (𝓝 1) := by
  simp only [familyCovariance_trace]
  exact M.mass

theorem resolvent_trace_limit :
    Tendsto (fun n => (familyCovariance (M.X n) * M.R n).trace.re / U.size n)
      (hyperfilter ℕ) (𝓝 (1 / 2)) := by
  have ht := (tendsto_const_nhds (x := (3 : ℝ) / 2)).sub M.trace_limit
  rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num] at ht
  refine ht.congr fun n => ?_
  have he := M.level n
  unfold covarianceObjective at he
  have hn : (U.size n : ℝ) ≠ 0 := by exact_mod_cast (U.positive n).ne'
  simp only [R]
  rw [sub_eq_iff_eq_add', ← add_div, he]
  field_simp

end MaximizingFamily

end

end B0191
