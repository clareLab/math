module

public import B0193.Algebra.CyclotomicRank

public section

namespace B0193

open LinearMap

theorem infinite_cokernel_of_fixed_kernel (p : ℕ) [Fact p.Prime] {R M W : Type}
    [CommRing R] [Algebra (PadicInt p) R] [AddCommGroup M] [Module R M]
    [Module (PadicInt p) M] [IsScalarTower (PadicInt p) R M] [Module.Finite (PadicInt p) M]
    [AddCommGroup W] [Module R W] [Module (PadicInt p) W] [IsScalarTower (PadicInt p) R W]
    (A : M →ₗ[R] W) (h : R) (hf : ∀ x ∈ ker A, h • x = x) (j : ℕ)
    (hi : Infinite (M ⧸ (Ideal.span {cyclotomicValue p j h} • (⊤ : Submodule R M)))) :
    Infinite (range A ⧸ (Ideal.span {cyclotomicValue p j h} • (⊤ : Submodule R (range A)))) := by
  let v := cyclotomicValue p j h
  let J := Ideal.span {v} • (⊤ : Submodule R M)
  let K := Ideal.span {v} • (⊤ : Submodule R (range A))
  have : Module.Finite (PadicInt p) (M ⧸ J) :=
    Module.Finite.of_surjective (J.mkQ.restrictScalars (PadicInt p)) J.mkQ_surjective
  obtain ⟨y, hy⟩ := exists_nontorsion p (M := M ⧸ J)
  obtain ⟨x, hx⟩ := J.mkQ_surjective y
  have he : J.map A.rangeRestrict = K := by
    unfold J K
    rw [Submodule.map_smul'', Submodule.map_top,
      range_eq_top.mpr A.surjective_rangeRestrict]
  have hk (z : M) (hz : z ∈ ker A) : (p : PadicInt p) • z ∈ J := by
    have hpow (n : ℕ) : h ^ n • z = z := by
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih => rw [pow_succ', mul_smul, ih, hf z hz]
    have hv : v • z = (p : PadicInt p) • z := by
      simp only [v, cyclotomicValue, Finset.sum_smul, hpow, Finset.sum_const,
        Finset.card_range, Nat.cast_smul_eq_nsmul]
    rw [← hv]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self v) Submodule.mem_top
  let g := LinearMap.toSpanSingleton (PadicInt p) (range A ⧸ K)
    (K.mkQ (A.rangeRestrict x))
  have : Infinite (PadicInt p) :=
    Infinite.of_injective (fun n : ℕ => (n : PadicInt p)) Nat.cast_injective
  refine Infinite.of_injective g ((injective_iff_map_eq_zero _).mpr ?_)
  intro r hr
  by_contra hn
  have hu : A.rangeRestrict (r • x) ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ (A.rangeRestrict (r • x)) = 0
    rw [map_smul_of_tower, map_smul_of_tower]
    exact hr
  rw [← he] at hu
  obtain ⟨z, hz, hez⟩ := hu
  have hker : r • x - z ∈ ker A := by
    rw [mem_ker, map_sub, sub_eq_zero]
    exact congrArg Subtype.val hez.symm
  have hJ := hk _ hker
  rw [smul_sub] at hJ
  have hp := J.smul_of_tower_mem (p : PadicInt p) hz
  have heq : J.mkQ ((p : PadicInt p) • r • x) = 0 :=
    (Submodule.Quotient.mk_eq_zero J).mpr ((J.sub_mem_iff_left hp).mp hJ)
  rw [map_smul_of_tower, map_smul_of_tower, hx, smul_smul] at heq
  exact hy _ (mul_ne_zero PadicInt.prime_p.ne_zero hn) heq

end B0193
