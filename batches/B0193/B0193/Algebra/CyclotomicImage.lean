module

public import B0193.Algebra.PrimitiveRank
import Mathlib.Algebra.Ring.GeomSum

public section

namespace B0193

variable {R : Type} [CommRing R]

theorem cyclotomic_congruent (p n : ℕ) {u x : R} (h : x ∣ u ^ (p ^ n) - 1) :
    x ∣ cyclotomicValue p n u - (p : R) := by
  have hh : x ∣ ∑ i ∈ Finset.range p, ((u ^ p ^ n) ^ i - 1) :=
    Finset.dvd_sum fun i _ => h.trans (sub_one_dvd_pow_sub_one _ i)
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    show (∑ i ∈ Finset.range p, (u ^ p ^ n) ^ i) = cyclotomicValue p n u from
      by simp only [cyclotomicValue, pow_mul]] at hh

theorem cyclotomic_dvd (p : ℕ) (u : R) {j n : ℕ} (hj : j < n) :
    cyclotomicValue p j u ∣ u ^ p ^ n - 1 := by
  have he : cyclotomicValue p j u * (u ^ p ^ j - 1) = u ^ p ^ (j + 1) - 1 := by
    unfold cyclotomicValue
    rw [pow_succ p, pow_mul u]
    simp only [pow_mul]
    exact geom_sum_mul _ _
  exact dvd_trans ⟨_, he.symm⟩ (dvd_pow_sub_one_of_dvd (pow_dvd_pow p hj))

variable (p : ℕ) [Fact p.Prime] [Algebra (PadicInt p) R]
  {M : Type} [AddCommGroup M] [Module R M] [Module (PadicInt p) M]
  [IsScalarTower (PadicInt p) R M] [Module.Finite (PadicInt p) M]

theorem infinite_cokernel_on_image (v w : R) (h : w ∣ v - (p : R))
    (hw : Infinite (M ⧸ (Ideal.span {w} • (⊤ : Submodule R M)))) :
    let N := Ideal.span {v} • (⊤ : Submodule R M)
    Infinite (N ⧸ (Ideal.span {w} • (⊤ : Submodule R N))) := by
  intro N
  let J := Ideal.span {w} • (⊤ : Submodule R M)
  let K := Ideal.span {w} • (⊤ : Submodule R N)
  have := Module.Finite.of_surjective (J.mkQ.restrictScalars (PadicInt p)) J.mkQ_surjective
  obtain ⟨y, hy⟩ := exists_nontorsion p (M := M ⧸ J)
  obtain ⟨x, hx⟩ := J.mkQ_surjective y
  let z : N := ⟨v • x, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self v)
    Submodule.mem_top⟩
  have hz : J.mkQ z.val = (p : PadicInt p) • y := by
    have hu : (v - (p : R)) • x ∈ J :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr h) Submodule.mem_top
    have he := (Submodule.Quotient.mk_eq_zero J).mpr hu
    rw [sub_smul] at he
    change J.mkQ (v • x - (p : R) • x) = 0 at he
    rw [map_sub, sub_eq_zero, map_smul, map_smul, hx, Nat.cast_smul_eq_nsmul] at he
    change J.mkQ (v • x) = _
    rw [map_smul, hx, Nat.cast_smul_eq_nsmul, he]
  have hmap : K.map N.subtype ≤ J := by
    unfold K J
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  let g := LinearMap.toSpanSingleton (PadicInt p) (N ⧸ K) (K.mkQ z)
  have : Infinite (PadicInt p) :=
    Infinite.of_injective (fun n : ℕ => (n : PadicInt p)) Nat.cast_injective
  refine Infinite.of_injective g ((injective_iff_map_eq_zero _).mpr ?_)
  intro r hr
  by_contra hn
  have hK : r • z ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hr
  have hJ : r • z.val ∈ J := hmap (Submodule.mem_map_of_mem hK)
  have he : J.mkQ (r • z.val) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hJ
  change r • J.mkQ z.val = 0 at he
  rw [hz, smul_smul] at he
  exact hy _ (mul_ne_zero hn PadicInt.prime_p.ne_zero) he

end B0193
