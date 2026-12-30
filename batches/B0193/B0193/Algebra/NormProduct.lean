module

public import B0193.Algebra.NormFiltration
import Mathlib.Algebra.Ring.GeomSum

public section

namespace B0193

theorem norm_product_succ (p a r : ℕ) [Fact p.Prime] :
    normProduct p a (r + 1) = normProduct p a r * normElement p (a + r) :=
  Finset.prod_range_succ _ _

theorem norm_product_mem (p a r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    normProduct p a r ∈ Ring.jacobson (Series p 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [norm_product_succ]
  exact Ideal.mul_mem_left _ _ (normElement_mem_jacobson p _ (Ideal.mem_span_singleton_self _))

theorem norm_product_mul (p a r : ℕ) [Fact p.Prime] :
    let c := (1 : Series p 1) + MvPowerSeries.X 0
    normProduct p a r * (c ^ p ^ a - 1) = c ^ p ^ (a + r) - 1 := by
  intro c
  induction r with
  | zero => simp [normProduct]
  | succ r ih =>
    rw [norm_product_succ, mul_comm, ← mul_assoc, mul_comm _ (normProduct p a r), ih,
      mul_comm, ← Nat.add_assoc, pow_succ p, pow_mul c]
    simp only [normElement, pow_mul, c]
    exact geom_sum_mul _ _

theorem norm_product_sub_dvd (p a r s : ℕ) [Fact p.Prime] :
    normProduct p a r ∣ normProduct p (a + r) s - (p : Series p 1) ^ s := by
  let c := (1 : Series p 1) + MvPowerSeries.X 0
  let u := normProduct p a r
  let f := Ideal.Quotient.mk (Ideal.span {u})
  have he : f (c ^ p ^ (a + r)) = 1 := by
    rw [← sub_eq_zero, ← map_one f, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr ⟨_, (norm_product_mul p a r).symm⟩
  have hn (j : ℕ) : f (normElement p (a + r + j)) = f p := by
    change f (∑ i ∈ Finset.range p, c ^ (p ^ (a + r + j) * i)) = f p
    have hc : f c ^ p ^ (a + r) = 1 := by rwa [← map_pow]
    simp only [map_sum, map_pow, pow_add p (a + r) j, pow_mul, hc, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_natCast]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (normProduct p (a + r) s - (p : Series p 1) ^ s) = 0
  rw [map_sub, map_pow, sub_eq_zero]
  simp only [normProduct, map_prod, hn, Finset.prod_const, Finset.card_range]

theorem relation_norm_product (p n₀ : ℕ) [Fact p.Prime] {Y : Type} [AddCommGroup Y]
    [Module (Series p 1) Y] (J : ℕ → Submodule (Series p 1) Y)
    (hj : ∀ n ≥ n₀, J (n + 1) = Ideal.span {normElement p n} • J n)
    (a : ℕ) (ha : n₀ ≤ a) (r : ℕ) :
    J (a + r) = Ideal.span {normProduct p a r} • J a := by
  induction r with
  | zero => simp [normProduct]
  | succ r ih =>
    rw [← Nat.add_assoc, hj _ (by omega), ih, norm_product_succ, mul_comm,
      ← Ideal.span_singleton_mul_span_singleton, Submodule.mul_smul]

end B0193
