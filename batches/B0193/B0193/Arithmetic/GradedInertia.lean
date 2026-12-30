module

public import B0193.Statements.Main
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

public section

open scoped Pointwise

namespace B0193

private theorem stabilizer_pow_iff {S G : Type} [CommRing S] [Group G]
    [MulSemiringAction G S] {P : Ideal S} {g : G}
    (hg : g ∈ MulAction.stabilizer G P) (i : ℕ) {x : S} :
    g • x ∈ P ^ i ↔ x ∈ P ^ i := by
  have he : g • (P ^ i) = P ^ i := by
    rw [Ideal.pointwise_smul_def, Ideal.map_pow, ← Ideal.pointwise_smul_def,
      MulAction.mem_stabilizer_iff.mp hg]
  have h := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P ^ i) (x := x)
  rwa [he] at h

theorem graded_inertia : Statements.GradedInertia := by
  intro S G _ _ _ _ P _ hP σ τ q hq hs ht hc hf i
  have hs' := P.inertia_le_stabilizer hs
  obtain ⟨u, hu, hne⟩ := P.exists_mem_pow_notMem_pow_succ hP Ideal.IsPrime.ne_top' i
  obtain ⟨a, e, he, ha⟩ := Ideal.exists_mul_add_mem_pow_succ hP u (σ • u) hu hne
    ((stabilizer_pow_iff hs' i).mpr hu)
  let f := Ideal.Quotient.mk (P ^ (i + 1))
  have hz (y : S) (hy : y ∈ P ^ (i + 1)) : f y = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hmul {x y : S} (hx : x ∈ P ^ i) (hy : y ∈ P) : f x * f y = 0 := by
    rw [← map_mul]
    exact hz _ (Ideal.mul_mem_mul hx hy)
  have scalar (x : S) (hx : x ∈ P ^ i) : f (σ • x) = f x * f a := by
    obtain ⟨d, z, hZ, rfl⟩ := Ideal.exists_mul_add_mem_pow_succ hP u x hu hne hx
    have hd := hmul hu (Ideal.mem_inertia.mp hs d)
    rw [map_sub, mul_sub, sub_eq_zero] at hd
    rw [smul_add, smul_mul', ← ha, map_add, map_mul, map_add, map_mul, hz e he,
      hz _ ((stabilizer_pow_iff hs' _).mpr hZ), map_add, map_mul, hz z hZ,
      add_zero, add_zero, add_zero, mul_right_comm, hd]
  have hpow (x : S) (hx : x ∈ P ^ i) (n : ℕ) :
      f (σ ^ n • x) = f x * f a ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' σ n, mul_smul, scalar _ ((stabilizer_pow_iff (pow_mem hs' n) i).mpr hx),
        ih, pow_succ (f a) n, mul_assoc]
  have hv := (stabilizer_pow_iff ht i).mpr hu
  have htau := hmul hv (hf a)
  rw [map_sub, mul_sub, sub_eq_zero, map_pow] at htau
  have heq : f (τ • u) * f a = f (τ • u) * f a ^ q := by
    rw [← scalar _ hv, ← mul_smul, hc.eq, mul_smul, ← ha, smul_add, smul_mul',
      map_add, map_mul, hz _ ((stabilizer_pow_iff ht _).mpr he), add_zero, htau]
  have hav : f (σ • (τ • u)) * f a ^ (q - 1) = f (σ • (τ • u)) := by
    rw [scalar _ hv, mul_assoc, ← pow_succ' (f a), Nat.sub_add_cancel hq, ← heq]
  have hm : a ^ (q - 1) - 1 ∈ P := by
    apply Ideal.mem_prime_of_mul_mem_pow hP
      (mt (stabilizer_pow_iff hs' (i + 1)).mp (mt (stabilizer_pow_iff ht (i + 1)).mp hne))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_pow, map_one, mul_sub,
      mul_one, hav, sub_self]
  intro x hx
  have h := hmul hx hm
  rw [map_sub, map_pow, map_one, mul_sub, mul_one, sub_eq_zero] at h
  exact Ideal.Quotient.eq.mp ((hpow x hx _).trans h)

end B0193
