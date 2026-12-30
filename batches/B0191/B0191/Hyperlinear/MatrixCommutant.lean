module

public import B0191.Hyperlinear.ScalarCommutant
public import B0191.Hyperlinear.MultiplierCommutation

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {G : Type} [Group G] {d : ℕ}

omit [Group G] in
theorem commutator_perturbation {A : ComplexMatrix d}
    (h : IsContractiveFamily (fun _ : Unit => A)) (u v : UnitaryMatrix d) :
    ‖matrixVector (v.val * A - A * v.val)‖ ≤
      ‖matrixVector (u.val * A - A * u.val)‖ + 2 * unitaryDistance u v := by
  have hh (X : ComplexMatrix d) : ‖matrixVector (X * A - A * X)‖ ≤ 2 * ‖matrixVector X‖ := by
    have h₁ := h.1 X
    have h₂ := h.2 X
    rw [familyVector_unit] at h₁ h₂
    rw [matrixVector_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [unitaryDistance_symm]
  have he : v.val * A - A * v.val = u.val * A - A * u.val +
      ((v.val - u.val) * A - A * (v.val - u.val)) := by
    rw [sub_mul, mul_sub]
    abel
  rw [he, matrixVector_add]
  exact (norm_add_le _ _).trans (add_le_add_right (hh _) _)

def UnitaryModel.HasMatrixGap (U : UnitaryModel G) : Prop :=
  ∀ X : ∀ n, ComplexMatrix (U.size n),
    (∀ n, IsContractiveFamily (fun _ : Unit => X n)) →
    (∀ g, Tendsto (fun n => ‖matrixVector ((U.unitary n g).val * X n -
      X n * (U.unitary n g).val)‖) (hyperfilter ℕ) (𝓝 0)) →
    Tendsto (fun n => ‖matrixVector (X n -
      ((X n).trace / U.size n) • (1 : ComplexMatrix (U.size n)))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 0)

theorem UnitaryModel.hasMatrixGap_of_gap (U : UnitaryModel G)
    {S : Finset G} {k : ℝ} (hk : 0 < k)
    (v : ∀ i, G → Bool → UnitaryMatrix (U.size i))
    (hv : ∀ g b, unitaryClass (fun n => v n g b) = U.toMonoidHom g)
    (hg : ∀ i, HasScalarGap S (v i) k) : U.HasMatrixGap := by
  intro X hx hi
  let f (n : ℕ) (j : S × Bool) :=
    ‖matrixVector ((v n j.1 j.2).val * X n - X n * (v n j.1 j.2).val)‖ ^ 2
  have ht (j : S × Bool) : Tendsto (fun n => f n j) (hyperfilter ℕ) (𝓝 0) := by
    have he := (unitaryClass_eq_iff (fun n => U.unitary n j.1)
      (fun n => v n j.1 j.2)).mp (hv j.1 j.2).symm
    have hh := (hi j.1).add (he.const_mul 2)
    rw [mul_zero, add_zero] at hh
    have hu := (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => commutator_perturbation (hx n) (U.unitary n j.1) (v n j.1 j.2)) hh).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hu
    exact hu
  have hh : Tendsto (fun n => (∑ j, f n j) / k) (hyperfilter ℕ) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => ht j).div_const k
  refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hh
  rw [le_div_iff₀ hk, mul_comm, matrixVector_norm_sq, ← mul_div_assoc]
  simp only [f, matrixVector_norm_sq, ← Finset.sum_div]
  exact (hg n).sum_bound _

theorem exists_matrix_gap [Countable G] (hT : B0062.Statements.HasPropertyT G)
    (hH : IsHyperlinear G) {a : G} (ha : a ≠ 1) :
    ∃ U : UnitaryModel G, U.HasMatrixGap ∧ U.toMonoidHom a ≠ 1 := by
  obtain ⟨S, k, _, hk, hm⟩ := exists_separated_models hT hH
  obtain ⟨U, v, hv, hl, hg, hs⟩ := hm a ha
  refine ⟨U, U.hasMatrixGap_of_gap hk v ?_ hg, ?_⟩
  · intro g b
    have he : unitaryClass (fun n => v n g true) = U.toMonoidHom g := by
      simp only [hv]
      rfl
    cases b
    · exact (unitaryClass_eq_of_sq (u := fun n => v n g true)
        (v := fun n => v n g false) (hl g)).symm.trans he
    exact he
  · intro he
    have hu : unitaryClass (fun n => U.unitary n a) =
        unitaryClass (1 : UnitarySequence U.size) := he.trans (map_one _).symm
    have ht := ((unitaryClass_eq_iff _ _).mp hu).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    obtain ⟨n, hn, hn'⟩ := (hs.and (ht.eventually_lt_const
      (show (0 : ℝ) < 1 / 21 by norm_num))).exists
    exact hn.not_gt hn'

end

end B0191
