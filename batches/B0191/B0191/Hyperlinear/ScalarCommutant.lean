module

public import B0191.Hyperlinear.UnitaryApproximation
public import B0191.Hyperlinear.UnitaryUltraproduct

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {G : Type} [Group G] {d : ℕ → ℕ}

theorem unitaryClass_eq_of_sq {u v : UnitarySequence d}
    (h : Tendsto (fun n => unitaryDistance (u n) (v n) ^ 2) (hyperfilter ℕ) (𝓝 0)) :
    unitaryClass u = unitaryClass v := by
  apply (unitaryClass_eq_iff _ _).mpr
  have ht := h.sqrt
  rw [Real.sqrt_zero] at ht
  exact ht.congr (fun n => Real.sqrt_sq (norm_nonneg _))

def UnitaryModel.HasScalarCommutant (U : UnitaryModel G) : Prop :=
  ∀ x : UnitarySequence U.size, (∀ g, Commute (U.toMonoidHom g) (unitaryClass x)) →
    Tendsto (fun n => ‖matrixVector ((x n).val -
      ((x n).val.trace / U.size n) • (1 : ComplexMatrix (U.size n)))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 0)

theorem UnitaryModel.hasScalarCommutant_of_gap (U : UnitaryModel G)
    {S : Finset G} {k : ℝ} (hk : 0 < k)
    (v : ∀ i, G → Bool → UnitaryMatrix (U.size i))
    (hv : ∀ g b, unitaryClass (fun n => v n g b) = U.toMonoidHom g)
    (hg : ∀ i, HasScalarGap S (v i) k) : U.HasScalarCommutant := by
  intro x hx
  let f (n : ℕ) (j : S × Bool) :=
    unitaryDistance (v n j.1 j.2 * x n) (x n * v n j.1 j.2) ^ 2
  have ht (j : S × Bool) : Tendsto (fun n => f n j) (hyperfilter ℕ) (𝓝 0) := by
    let y : UnitarySequence U.size := fun n => v n j.1 j.2
    have hc : unitaryClass (y * x) = unitaryClass (x * y) := by
      rw [map_mul, map_mul, show unitaryClass y = U.toMonoidHom j.1 from hv _ _]
      exact (hx _).eq
    have hh := ((unitaryClass_eq_iff _ _).mp hc).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hh
    exact hh
  have hh : Tendsto (fun n => (∑ j, f n j) / k) (hyperfilter ℕ) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => ht j).div_const k
  refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hh
  rw [le_div_iff₀ hk, mul_comm, matrixVector_norm_sq, ← mul_div_assoc]
  have he (j : S × Bool) : f n j = hilbertSchmidtSq
      ((v n j.1 j.2).val * (x n).val - (x n).val * (v n j.1 j.2).val) / U.size n := by
    unfold f unitaryDistance
    rw [matrixVector_norm_sq]
    rfl
  simp only [he, ← Finset.sum_div]
  exact (hg n).sum_bound _

theorem exists_scalar_model [Countable G] (hT : B0062.Statements.HasPropertyT G)
    (hH : IsHyperlinear G) {a : G} (ha : a ≠ 1) :
    ∃ U : UnitaryModel G, U.HasScalarCommutant ∧ U.toMonoidHom a ≠ 1 := by
  obtain ⟨S, k, _, hk, hm⟩ := exists_separated_models hT hH
  obtain ⟨U, v, hv, hl, hg, hs⟩ := hm a ha
  refine ⟨U, U.hasScalarCommutant_of_gap hk v ?_ hg, ?_⟩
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
