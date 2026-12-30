module

public import B0191.Hyperlinear.CovarianceEnergy

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H) {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  {Y : ∀ n, I n → ComplexMatrix (U.size n)}

theorem energy_tendsto
    (L : ∀ n, J n → ComplexMatrix (U.size n * U.size n))
    (hq : ∀ n, (1 - ∑ j, star (L n j) * L n j).PosSemidef)
    (hp : ∀ n, (1 - ∑ j, L n j * star (L n j)).PosSemidef)
    (hy : ∀ n, familyCovariance (Y n) =
      ∑ j, L n j * familyCovariance (M.X n) * star (L n j))
    (hc : ∀ n, IsContractiveFamily (Y n)) (hi : U.PreservesFamily H Y)
    (hm : Tendsto (fun n => ‖familyVector (Y n)‖ ^ 2) (hyperfilter ℕ) (𝓝 1)) :
    let C := fun n j => M.R n * L n j - L n j * M.R n
    Tendsto (fun n => ∑ j, (Spectral.hilbertSchmidtSq (C n j) / (M.c n * U.size n) +
        ‖familyVector (applyToFamily (C n j) (M.X n))‖ ^ 2))
      (hyperfilter ℕ) (𝓝 0) := by
  let C := fun n j => M.R n * L n j - L n j * M.R n
  let E (n) := ∑ j, (Spectral.hilbertSchmidtSq (C n j) / (M.c n * U.size n) +
    ‖familyVector (applyToFamily (C n j) (M.X n))‖ ^ 2)
  have he (n) : 0 ≤ E n := by
    have := M.positive n
    exact Finset.sum_nonneg fun j _ => add_nonneg
      (div_nonneg (Spectral.hilbertSchmidtSq_nonneg _) (by positivity)) (sq_nonneg _)
  have ht := (M.mass.sub hm).const_mul 2
  rw [sub_self, mul_zero] at ht
  change Tendsto E _ _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / 2 := half_pos hε
  filter_upwards [M.maximal I Y hc hi _ hε', ht.eventually_lt_const hε'] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he n)]
  have hu : E n ≤ familyFunctional (M.R n) (Y n) - familyFunctional (M.R n) (M.X n) +
      2 * (‖familyVector (M.X n)‖ ^ 2 - ‖familyVector (Y n)‖ ^ 2) :=
    covariance_energy_bound (U.positive n) (M.positive n) (L n) (hq n) (hp n) (hy n)
  have hv : familyFunctional (M.R n) (Y n) ≤ familyFunctional (M.R n) (M.X n) + ε / 2 := hn
  linarith only [hu, hv, hn']

theorem intertwining_tendsto
    (L : ∀ n, J n → ComplexMatrix (U.size n * U.size n))
    (hq : ∀ n, (1 - ∑ j, star (L n j) * L n j).PosSemidef)
    (hp : ∀ n, (1 - ∑ j, L n j * star (L n j)).PosSemidef)
    (hy : ∀ n, familyCovariance (Y n) =
      ∑ j, L n j * familyCovariance (M.X n) * star (L n j))
    (hc : ∀ n, IsContractiveFamily (Y n)) (hi : U.PreservesFamily H Y)
    (hm : Tendsto (fun n => ‖familyVector (Y n)‖ ^ 2) (hyperfilter ℕ) (𝓝 1)) :
    Tendsto (fun n => ∑ j, ‖familyVector
      (applyToFamily (M.R n * L n j - L n j * M.R n) (M.X n))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun n => ?_)
    (M.energy_tendsto L hq hp hy hc hi hm)
  have := M.positive n
  exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left
    (div_nonneg (Spectral.hilbertSchmidtSq_nonneg _) (by positivity))

end MaximizingFamily

end

end B0191
