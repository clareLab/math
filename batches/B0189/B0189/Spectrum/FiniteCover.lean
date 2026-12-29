module

public import B0189.Spectrum.Compactness

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {φ ψ : Graph → ℝ} {D : Graph}

theorem order_pos_of_spectralPoint_lt (hp : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (hq : ψ ∈ asymptoticSpectrum ClassicalCohomomorphism) (hd : φ D < ψ D) : 0 < D.n := by
  have he := (spectralPoint_nonneg hp D).trans_lt (hd.trans_le (spectralPoint_le_order hq D))
  exact_mod_cast he

theorem exists_graph_of_not_le (hp : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (hq : ψ ∈ asymptoticSpectrum ClassicalCohomomorphism) (hn : ¬ ψ ≤ φ) :
    ∃ G, 4 * φ G < ψ G := by
  obtain ⟨D, hd⟩ : ∃ D, φ D < ψ D := by
    by_contra! h
    exact hn h
  have hpos := one_pos.trans_le (one_le_spectralPoint hp (order_pos_of_spectralPoint_lt hp hq hd))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 : ℝ) ((one_lt_div hpos).mpr hd)
  rw [div_pow, lt_div_iff₀ (pow_pos hpos k)] at hk
  refine ⟨strongPower D k, ?_⟩
  rwa [spectralPoint_strongPower hp, spectralPoint_strongPower hq]

theorem exists_finite_cover (hp : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    {K : Set (Graph → ℝ)} (hc : IsCompact K)
    (hs : K ⊆ asymptoticSpectrum ClassicalCohomomorphism)
    (hn : ∀ ψ ∈ K, ¬ ψ ≤ φ) :
    ∃ s : Finset Graph, ∀ ψ ∈ K, ∃ D ∈ s, 4 * φ D < ψ D := by
  let U := fun D : Graph => {ψ : Graph → ℝ | 4 * φ D < ψ D}
  have ho : ∀ D, IsOpen (U D) :=
    fun D => isOpen_lt continuous_const (continuous_apply D)
  have he : K ⊆ ⋃ D, U D := by
    intro ψ hψ
    exact Set.mem_iUnion.mpr (exists_graph_of_not_le hp (hs hψ) (hn ψ hψ))
  obtain ⟨s, hu⟩ := hc.elim_finite_subcover U ho he
  refine ⟨s, fun ψ hψ => ?_⟩
  obtain ⟨D, hd⟩ := Set.mem_iUnion.mp (hu hψ)
  obtain ⟨hm, hlt⟩ := Set.mem_iUnion.mp hd
  exact ⟨D, hm, hlt⟩

theorem exists_scale (hp : φ ∈ asymptoticSpectrum ClassicalCohomomorphism)
    (D : Graph) (T : ℝ) (ht : 0 ≤ T) :
    ∃ (C : Graph) (n : ℕ), 0 < n ∧ φ C ≤ n ∧
      ∀ ψ ∈ asymptoticSpectrum ClassicalCohomomorphism, 4 * φ D < ψ D → T * n < ψ C := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * T) (by norm_num : (1 : ℝ) < 4)
  let a := φ D ^ k
  have ha := pow_nonneg (spectralPoint_nonneg hp D) k
  refine ⟨strongPower D k, ⌊a⌋₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [spectralPoint_strongPower hp, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one a).le
  intro ψ hψ hd
  have hD : φ D < ψ D := by linarith [spectralPoint_nonneg hp D]
  have h1 := one_le_spectralPoint hp (order_pos_of_spectralPoint_lt hp hψ hD)
  have h2 : (1 : ℝ) ≤ a := one_le_pow₀ h1
  have hn : (↑(⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * a := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ a from ha)]
  rw [spectralPoint_strongPower hψ]
  calc
    T * ↑(⌊a⌋₊ + 1 : ℕ) ≤ T * (2 * a) := mul_le_mul_of_nonneg_left hn ht
    _ = 2 * T * a := by ring
    _ < 4 ^ k * a := mul_lt_mul_of_pos_right hk (one_pos.trans_le h2)
    _ = (4 * φ D) ^ k := (mul_pow _ _ _).symm
    _ ≤ ψ D ^ k := pow_le_pow_left₀ (by linarith) hd.le _

end B0189

end
