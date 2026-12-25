module

public import B0114.Chain.Triangular
public import B0114.Statements.Main
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace B0114

open Matrix MeasureTheory ProbabilityTheory

def chainSet (n : ℕ) (J : Finset ℕ) (T : ℕ → Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ a ∈ J, 0 < ∑ l ∈ T a, (x l - (∑ i, x i) / n)}

theorem isOpen_chainSet (n : ℕ) (J : Finset ℕ) (T : ℕ → Finset (Fin n)) :
    IsOpen (chainSet n J T) := by
  have h : chainSet n J T = ⋂ a ∈ J, {x : EuclideanSpace ℝ (Fin n) |
      0 < ∑ l ∈ T a, (x l - (∑ i, x i) / (n : ℝ))} := by
    ext x
    simp [chainSet]
  rw [h]
  refine isOpen_biInter_finset fun a _ => isOpen_lt continuous_const ?_
  have hc : ∀ l : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) => x l := fun l =>
    (EuclideanSpace.proj l).continuous
  exact continuous_finsetSum _ fun l _ =>
    (hc l).sub ((continuous_finsetSum _ fun i _ => hc i).div_const _)

theorem sum_sub_mean_eq_zero {n : ℕ} (hn : n ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ l, (x l - (∑ i, x i) / n) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn', sub_self]

theorem measureReal_chainSet_eq {n : ℕ} (J : Finset ℕ) (A : ℕ → Finset (Fin n))
    (hcard : ∀ a ∈ J, (A a).card = a) (hmono : ∀ a ∈ J, ∀ a' ∈ J, a ≤ a' → A a ⊆ A a') :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (chainSet n J A) =
      centeredSumProbability n J := by
  obtain ⟨τ, hτ⟩ := exists_equiv_of_chain J A hcard hmono
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ τ
  have hL : ∀ x : EuclideanSpace ℝ (Fin n), ∀ l, L x l = x (τ.symm l) := fun x l => rfl
  have hpre : chainSet n J A =
      L ⁻¹' chainSet n J fun a => Finset.univ.filter fun l => l.val < a := by
    ext x
    simp only [chainSet, Set.mem_preimage, Set.mem_ofPred_eq]
    have hmean : ∑ i, L x i = ∑ i, x i := by
      simp only [hL]
      exact Equiv.sum_comp τ.symm fun i => x i
    refine forall₂_congr fun a ha => ?_
    rw [hmean]
    have : ∑ l ∈ A a, (x l - (∑ i, x i) / n) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < a), (L x l - (∑ i, x i) / n) := by
      refine Finset.sum_equiv τ (fun l => ?_) (fun l _ => ?_)
      · simp [hτ a ha l]
      · rw [hL, Equiv.symm_apply_apply]
    rw [this]
  rw [hpre, centeredSumProbability]
  have hmeas := (isOpen_chainSet n J fun a => Finset.univ.filter fun l => l.val < a).measurableSet
  rw [Measure.real, Measure.real, ← Measure.map_apply L.continuous.measurable hmeas,
    stdGaussian_map]
  rfl

theorem coordinateChainRank :
    ∀ (K : Type) [Field K] (m n : ℕ) (J : Finset ℕ), (∀ a ∈ J, 1 ≤ a ∧ a < n) →
      ∀ (A : Fin m → ℕ → Finset (Fin n)), (∀ i, ∀ a ∈ J, (A i a).card = a) →
      (∀ i, ∀ a ∈ J, ∀ a' ∈ J, a ≤ a' → A i a ⊆ A i a') →
      ∀ (b : Fin m → ℕ) (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K),
      (∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i))) →
      (∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) → ∃ a ∈ J, ∃ a' ∈ J, A j a = (A i a')ᶜ) →
      centeredSumProbability n J * (∑ i, (b i : ℝ)) ≤ M.rank := by
  intro K _ m n J hJ A hcard hmono b M hunit hsupp
  classical
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hdisj : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∀ z, z ∈ chainSet n J (A i) → z ∉ chainSet n J (A j) := by
    intro i j hij hne z hzi hzj
    obtain ⟨a, ha, a', ha', hA⟩ := hsupp i j hij hne
    have hn : n ≠ 0 := by have := (hJ a ha).2; omega
    have h1 := hzi a' ha'
    have h2 := hzj a ha
    rw [hA] at h2
    have hsum := sum_sub_mean_eq_zero hn z
    rw [← Finset.sum_compl_add_sum (A i a')] at hsum
    linarith
  have hpt : ∀ z, ∑ i, (chainSet n J (A i)).indicator (fun _ => (b i : ℝ)) z ≤ M.rank := by
    intro z
    have hI := sum_le_rank_of_upper_zero M hunit
      (Finset.univ.filter fun i => z ∈ chainSet n J (A i)) (by
        intro i hi j hj hij x y
        by_contra hxy
        exact hdisj i j hij ⟨x, y, hxy⟩ z (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    have : ∑ i, (chainSet n J (A i)).indicator (fun _ => (b i : ℝ)) z =
        ((∑ i ∈ Finset.univ.filter fun i => z ∈ chainSet n J (A i), b i : ℕ) : ℝ) := by
      push_cast
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator_apply]
    rw [this]
    exact_mod_cast hI
  have hmeas : ∀ i, MeasurableSet (chainSet n J (A i)) := fun i =>
    (isOpen_chainSet n J (A i)).measurableSet
  have hint : ∫ z, ∑ i, (chainSet n J (A i)).indicator (fun _ => (b i : ℝ)) z ∂μ =
      ∑ i, (b i : ℝ) * centeredSumProbability n J := by
    rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hmeas i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hmeas i), smul_eq_mul,
      measureReal_chainSet_eq J (A i) (hcard i) (hmono i), mul_comm]
  have hle : ∫ z, ∑ i, (chainSet n J (A i)).indicator (fun _ => (b i : ℝ)) z ∂μ ≤
      ∫ _, (M.rank : ℝ) ∂μ :=
    integral_mono (integrable_finsetSum _ fun i _ => (integrable_const _).indicator (hmeas i))
      (integrable_const _) hpt
  have hconst : ∫ _, (M.rank : ℝ) ∂μ = M.rank := by simp [μ]
  rw [hint, hconst] at hle
  rw [Finset.mul_sum]
  calc ∑ i, centeredSumProbability n J * (b i : ℝ) = ∑ i, (b i : ℝ) * centeredSumProbability n J :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ M.rank := hle

end B0114
