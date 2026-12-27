module

public import B0166.PowerSubspace.Theorem
public import B0166.Contracted.Frobenius

@[expose] public section

noncomputable section

namespace B0166

open Module Finset

def powerSpan {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (μ : BilinearProduct R A) (q : ℕ) : Submodule R A :=
  Submodule.span R (Set.range (power μ q))

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (μ : BilinearProduct K M)
  (hμ : IsCommAssocProduct μ) (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
theorem natCast_ne_zero_of_lt {i : ℕ} (h1 : 1 ≤ i) (h2 : i < p) : (i : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hd
  exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

include hμ

omit [Field K] [AddCommGroup M] [Module K M] hμ [CharP K p] in
theorem one_le_prime_pow (a : ℕ) : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos

theorem power_linearCombination (a : ℕ) {ι : Type*} (s : Finset ι) (c : ι → K) (v : ι → M) :
    power μ (p ^ a) (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i ^ (p ^ a) • power μ (p ^ a) (v i) := by
  rw [power_sum_char μ hμ p a]
  exact sum_congr rfl fun i _ => power_smul μ (one_le_prime_pow p a) _ _

theorem powerSpan_eq_span_basis (a : ℕ) {ι : Type*} [Fintype ι] (b : Basis ι K M) :
    powerSpan μ (p ^ a) = Submodule.span K (Set.range fun i => power μ (p ^ a) (b i)) := by
  apply le_antisymm
  · rw [powerSpan, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, power_linearCombination μ hμ p a]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨b i, rfl⟩)

omit [CharP K p] in
theorem powerSpan_mul_mem (a : ℕ) {x y : M} (hx : x ∈ powerSpan μ (p ^ a))
    (hy : y ∈ powerSpan μ (p ^ a)) : μ x y ∈ powerSpan μ (p ^ a) := by
  have hmem := Submodule.apply_mem_map₂ μ hx hy
  rw [powerSpan, Submodule.map₂_span_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  exact ⟨μ s t, (power_product μ hμ (one_le_prime_pow p a) s t)⟩

theorem exists_power_eq_of_mem [IsAlgClosed K] (a : ℕ) {w : M}
    (hw : w ∈ powerSpan μ (p ^ a)) : ∃ x, power μ (p ^ a) x = w := by
  have hq := one_le_prime_pow p a
  induction hw using Submodule.span_induction with
  | mem w hw => exact hw
  | zero => exact ⟨0, power_zero_vector μ _⟩
  | add w w' _ _ h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    exact ⟨x + x', power_add_char μ hμ p a x x'⟩
  | smul c w _ h =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < p ^ a)
    exact ⟨d • x, by rw [power_smul μ hq, hd]⟩


theorem exists_powerSpan_subspace [FiniteDimensional K M] (a : ℕ) (V : Submodule K M)
    (hroot : ∀ c : K, ∃ d : K, d ^ (p ^ a) = c)
    (hV : ∀ v ∈ V, v ≠ 0 → power μ (p ^ a) v ≠ 0) :
    ∃ U : Submodule K M, U ≤ powerSpan μ (p ^ a) ∧ finrank K U = finrank K V ∧
      ∀ w ∈ U, ∃ v ∈ V, power μ (p ^ a) v = w := by
  let bV := Module.finBasis K V
  let Φ : (Fin (finrank K V) → K) →ₗ[K] M :=
    Fintype.linearCombination K fun i => power μ (p ^ a) (bV i : M)
  choose root hroot using hroot
  have hΦ : ∀ c, Φ c = power μ (p ^ a) (∑ i, root (c i) • (bV i : M)) := by
    intro c
    rw [power_linearCombination μ hμ p a, Fintype.linearCombination_apply]
    exact sum_congr rfl fun i _ => by rw [hroot]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, hΦ] at hc
    have hmem : ∑ i, root (c i) • (bV i : M) ∈ V :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bV i).2
    have h0 : ∑ i, root (c i) • (bV i : M) = 0 := by
      by_contra hne
      exact hV _ hmem hne hc
    have h0' : ∑ i, root (c i) • bV i = 0 := Subtype.ext (by simpa using h0)
    have hlin := Fintype.linearIndependent_iff.mp bV.linearIndependent _ h0'
    rw [Submodule.mem_bot]
    funext i
    rw [← hroot (c i), hlin i, zero_pow (by have := one_le_prime_pow p a; omega)]
    rfl
  refine ⟨LinearMap.range Φ, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    rw [hΦ]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bV i).2, (hΦ c).symm⟩

theorem frobenius_span_bound_closed [IsAlgClosed K] [FiniteDimensional K M]
    (hnil : IsNilpotentProduct (binaryProduct μ)) :
    p * finrank K (powerSpan μ p) ≤ finrank K M := by
  let bR := Module.finBasis K (powerSpan μ p)
  have hβ : ∀ i, ∃ β, power μ p β = (bR i : M) := fun i => by
    have := exists_power_eq_of_mem μ hμ p 1 (by rw [pow_one]; exact (bR i).2)
    simpa [pow_one] using this
  choose β hβ using hβ
  let Φ : (Fin (finrank K (powerSpan μ p)) → K) →ₗ[K] M := Fintype.linearCombination K β
  have hpow : ∀ c, power μ p (Φ c) = ∑ i, c i ^ p • (bR i : M) := by
    intro c
    have := power_linearCombination μ hμ p 1 univ c β
    rw [pow_one] at this
    rw [Fintype.linearCombination_apply, this]
    exact sum_congr rfl fun i _ => by rw [hβ]
  have hzero : ∀ c, power μ p (Φ c) = 0 → c = 0 := by
    intro c hc
    rw [hpow] at hc
    have h0 : ∑ i, c i ^ p • bR i = 0 := Subtype.ext (by simpa using hc)
    have hlin := Fintype.linearIndependent_iff.mp bR.linearIndependent _ h0
    funext i
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp (hlin i)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    exact hzero c (by rw [hc, power_zero_vector])
  have hV : NonzeroPowers μ p (LinearMap.range Φ) := by
    rintro _ ⟨c, rfl⟩ hne h0
    exact hne (by rw [hzero c h0, map_zero])
  have hcore := corePowerBound K p (Fact.out : p.Prime).pos
    (fun i h1 h2 => natCast_ne_zero_of_lt (K := K) p h1 h2) M μ hμ hnil _ hV
  rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at hcore

end B0166
