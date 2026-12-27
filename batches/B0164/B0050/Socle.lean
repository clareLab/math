module

public import B0050.Counting
public import B0050.Decomposition
public import B0050.Independence

@[expose] public section

namespace B0050

open Polynomial Module Finset

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {A : Module.End F V}

theorem exists_irreducible_aeval_eq_zero [FiniteDimensional F V] (W : Submodule F V)
    (hW : ∀ x ∈ W, A x ∈ W) (hne : W ≠ ⊥) :
    ∃ p : F[X], p.Monic ∧ Irreducible p ∧ ∃ x ∈ W, x ≠ 0 ∧ aeval A p x = 0 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  suffices h : ∀ f : F[X], f ≠ 0 → ∀ v ∈ W, v ≠ 0 → aeval A f v = 0 →
      ∃ p : F[X], p.Monic ∧ Irreducible p ∧ ∃ x ∈ W, x ≠ 0 ∧ aeval A p x = 0 from
    h _ (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)) v hv hv0
      (by rw [minpoly.aeval, LinearMap.zero_apply])
  intro f
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => absurd rfl h
  | unit u hu =>
    intro _ v _ hv0 huv
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C, Module.algebraMap_end_apply, smul_eq_zero] at huv
    exact absurd (huv.resolve_left hc.ne_zero) hv0
  | mul a q ha hq ih =>
    intro _ v hv hv0 hqv
    by_cases hx : aeval A a v = 0
    · exact ih ha v hv hv0 hx
    · refine ⟨q * C q.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hq.ne_zero,
        (associated_mul_unit_right _ _ (isUnit_C.mpr
          (inv_ne_zero (leadingCoeff_ne_zero.mpr hq.ne_zero)).isUnit)).irreducible hq,
        aeval A a v, aeval_apply_mem W hW hv a, hx, ?_⟩
      rw [mul_comm, aeval_C_mul_apply, ← mul_apply_eq_comp, ← map_mul, hqv, smul_zero]

noncomputable def socleFiltration (A : Module.End F V) (p : F[X]) (j : ℕ) : Submodule F V :=
  LinearMap.ker (aeval A p) ⊓ LinearMap.range (aeval A (p ^ j))

theorem socleFiltration_invariant (p : F[X]) (j : ℕ) :
    ∀ x ∈ socleFiltration A p j, A x ∈ socleFiltration A p j := by
  rintro _ ⟨hx, y, rfl⟩
  refine ⟨?_, A y, ?_⟩
  · have h := aeval_aeval_comm (A := A) p X (aeval A (p ^ j) y)
    rw [aeval_X] at h
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
    rw [h, hx, map_zero]
  · have h := aeval_aeval_comm (A := A) (p ^ j) X y
    rwa [aeval_X] at h

theorem aeval_prime_aeval_pow {p : F[X]} {e : ℕ} (he : 0 < e) {y : V}
    (hy : aeval A (p ^ e) y = 0) : aeval A p (aeval A (p ^ (e - 1)) y) = 0 := by
  rw [← mul_apply_eq_comp, ← map_mul, ← pow_succ', show e - 1 + 1 = e by omega, hy]

theorem aeval_pow_mem_socleFiltration {p : F[X]} {e j : ℕ} (hj : j < e) {y : V}
    (hy : aeval A (p ^ e) y = 0) : aeval A (p ^ (e - 1)) y ∈ socleFiltration A p j := by
  refine ⟨aeval_prime_aeval_pow (by omega) hy, aeval A (p ^ (e - 1 - j)) y, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, ← pow_add, show j + (e - 1 - j) = e - 1 by omega]

namespace CyclicDecomposition

variable {ι : Type*} [Fintype ι] (D : CyclicDecomposition A ι)

noncomputable def socleGen (i : ι) : V :=
  aeval A (D.prime i ^ (D.exponent i - 1)) (D.gen i)

theorem aeval_prime_socleGen (i : ι) : aeval A (D.prime i) (D.socleGen i) = 0 :=
  aeval_prime_aeval_pow (D.exponent_pos i) (D.aeval_gen i)

theorem socleGen_ne_zero (i : ι) : D.socleGen i ≠ 0 := by
  intro h
  rw [socleGen, D.aeval_gen_eq_zero_iff] at h
  have := (pow_dvd_pow_iff (D.irreducible i).ne_zero (D.irreducible i).not_isUnit).mp h
  have := D.exponent_pos i
  omega

theorem finrank_cyclicSubspace_socleGen [FiniteDimensional F V] (i : ι) :
    finrank F (cyclicSubspace A (D.socleGen i)) = (D.prime i).natDegree :=
  finrank_cyclicSubspace_eq (D.monic i) (D.irreducible i) (D.aeval_prime_socleGen i)
    (D.socleGen_ne_zero i)

theorem cyclicSubspace_socleGen_le (i : ι) :
    cyclicSubspace A (D.socleGen i) ≤ cyclicSubspace A (D.gen i) :=
  cyclicSubspace_le_of_mem (aeval_mem_cyclicSubspace _ _)

open Classical in
theorem socleFiltration_le (p : F[X]) (hpm : p.Monic) (hp : Irreducible p) (j : ℕ) :
    socleFiltration A p j ≤
      ⨆ k ∈ univ.filter (fun k => D.prime k = p ∧ j < D.exponent k),
        cyclicSubspace A (D.socleGen k) := by
  rintro _ ⟨hv, w, rfl⟩
  obtain ⟨a, rfl⟩ := D.exists_sum w
  have hdiv : ∀ k, D.prime k ^ D.exponent k ∣ p ^ (j + 1) * a k := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum, map_sum] at hv
    refine (D.sum_eq_zero_iff (fun k => p ^ (j + 1) * a k)).mp ?_
    rw [← hv]
    refine sum_congr rfl fun k _ => ?_
    simp only [pow_succ', mul_assoc, map_mul, mul_apply_eq_comp]
  rw [map_sum]
  rw [← sum_subset (subset_univ (univ.filter (fun k => D.prime k = p ∧ j < D.exponent k)))
    (fun k _ hk => ?_)]
  · refine Submodule.sum_mem_biSup fun k hk => ?_
    obtain ⟨hkp, hkj⟩ := (mem_filter.mp hk).2
    have h := hdiv k
    rw [hkp, show D.exponent k = (j + 1) + (D.exponent k - 1 - j) by omega, pow_add] at h
    obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp h
    refine ⟨c, ?_⟩
    rw [cyclicMap_apply, socleGen, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp,
      ← map_mul, hc, hkp, ← mul_assoc, ← pow_add, show j + (D.exponent k - 1 - j) =
        D.exponent k - 1 by omega, mul_comm]
  · rw [mem_filter] at hk
    rw [← mul_apply_eq_comp, ← map_mul]
    by_cases hkp : D.prime k = p
    · have hle : D.exponent k ≤ j := by
        by_contra h
        exact hk ⟨mem_univ k, hkp, by omega⟩
      refine aeval_dvd_eq_zero (D.aeval_gen k) (dvd_mul_of_dvd_left ?_ _)
      rw [hkp]
      exact pow_dvd_pow p hle
    · have hcop : IsCoprime (D.prime k ^ D.exponent k) (p ^ (j + 1)) :=
        (isCoprime_of_monic_of_ne (D.monic k) (D.irreducible k) hpm hp hkp).pow
      exact aeval_dvd_eq_zero (D.aeval_gen k)
        (dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left (hdiv k)) _)

open Classical in
theorem finrank_socleFiltration_le [FiniteDimensional F V] (p : F[X]) (hpm : p.Monic)
    (hp : Irreducible p) (j : ℕ) :
    finrank F (socleFiltration A p j) ≤
      (univ.filter (fun k => D.prime k = p ∧ j < D.exponent k)).card * p.natDegree := by
  refine (Submodule.finrank_mono (D.socleFiltration_le p hpm hp j)).trans
    ((finrank_biSup_le _ _).trans ?_)
  rw [card_eq_sum_ones, sum_mul]
  exact sum_le_sum fun k hk => by
    rw [D.finrank_cyclicSubspace_socleGen, (mem_filter.mp hk).2.1, one_mul]

open Classical in
theorem independentModulo_socleGen (p : F[X]) (hpm : p.Monic) (hp : Irreducible p) (j : ℕ) :
    IndependentModulo (socleFiltration A p j) (fun k => cyclicSubspace A (D.socleGen k))
      (univ.filter (fun k => D.prime k = p ∧ D.exponent k = j)) := by
  intro w hw hs k hk
  set I := univ.filter (fun k => D.prime k = p ∧ D.exponent k = j)
  set I' := univ.filter (fun k => D.prime k = p ∧ j < D.exponent k)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp
    (D.socleFiltration_le p hpm hp j hs)
  have hdisj : Disjoint I I' := disjoint_filter.mpr fun k _ h1 h2 => by omega
  let u : ι → V := fun k => if k ∈ I then w k else -(μ k : V)
  have hu : ∑ k ∈ I ∪ I', u k = 0 := by
    rw [sum_union hdisj, sum_congr rfl (fun k hk => ite_eq_left hk),
      sum_congr rfl (fun k hk => ite_eq_right (disjoint_right.mp hdisj hk)), sum_neg_distrib, hμ,
      add_neg_cancel]
  have hmem : ∀ k ∈ I ∪ I', u k ∈ cyclicSubspace A (D.gen k) := fun k hk => by
    by_cases hkI : k ∈ I
    · simp only [u, hkI, ite_true]
      exact D.cyclicSubspace_socleGen_le k (hw k hkI)
    · simp only [u, hkI, ite_false]
      exact Submodule.neg_mem _ (D.cyclicSubspace_socleGen_le k (μ k).2)
  have := D.eq_zero_of_sum_eq_zero (I ∪ I') u hmem hu k (mem_union_left _ hk)
  simpa [u, hk] using this

theorem independentModulo_bot (J : Finset ι) :
    IndependentModulo ⊥ (fun k => cyclicSubspace A (D.socleGen k)) J := by
  intro w hw hs
  rw [Submodule.mem_bot] at hs
  exact D.eq_zero_of_sum_eq_zero J w (fun k hk => D.cyclicSubspace_socleGen_le k (hw k hk)) hs

end CyclicDecomposition

end B0050
