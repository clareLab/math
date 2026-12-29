module

public import B0188.ProP.NilpotentQuotient

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Module LinearMap

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] {H : Type w} [Group H]
  (f : C →* H) (g : C)

theorem exists_mul_difference_of_kernel [Finite C] (hs : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.zpowers g) (x : MonoidAlgebra k C)
    (hx : mapDomainAlgHom k k f x = 0) : ∃ y, x = y * (single g 1 - 1) := by
  classical
  choose r hr using hs
  have he (z : MonoidAlgebra k C) : ∃ y,
      z - mapDomain r (mapDomain f z) = y * (single g 1 - 1) := by
    induction z using induction_linear with
    | zero => exact ⟨0, by simp [mapDomain_zero]⟩
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      refine ⟨u + v, ?_⟩
      rw [mapDomain_add, mapDomain_add, add_mul, ← hu, ← hv]
      abel
    | single a s =>
      have hm : (r (f a))⁻¹ * a ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hr, inv_mul_cancel]
      obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr (hk hm) : _)
      refine ⟨single (r (f a)) s * ∑ i ∈ Finset.range n, single g (1 : k) ^ i, ?_⟩
      rw [mapDomain_single, mapDomain_single, mul_assoc, geom_sum_mul, mul_sub, single_pow,
        one_pow, single_mul_single, mul_one, mul_one, show g ^ n = _ from hn, mul_inv_cancel_left]
  obtain ⟨y, hy⟩ := he x
  have h : mapDomain f x = 0 := hx
  rw [h, mapDomain_zero, sub_zero] at hy
  exact ⟨y, hy⟩

def quotientColumns (k : Type u) [Field k] (a : ℕ) :
    (Fin a → MonoidAlgebra k C) →ₗ[k] Fin a → MonoidAlgebra k H :=
  LinearMap.pi fun i => (mapDomainAlgHom k k f).toLinearMap ∘ₗ LinearMap.proj i

def columnMulRight (a : ℕ) (z : MonoidAlgebra k C) :
    Module.End k (Fin a → MonoidAlgebra k C) :=
  LinearMap.pi fun i => LinearMap.mulRight k z ∘ₗ LinearMap.proj i

theorem columnMulRight_pow (a : ℕ) (z : MonoidAlgebra k C) (m : ℕ)
    (x : Fin a → MonoidAlgebra k C) (i : Fin a) :
    ((columnMulRight a z) ^ m) x i = x i * z ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one]; rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((columnMulRight a z) ^ m) x i * z = _
    rw [ih, pow_succ, mul_assoc]

theorem single_sub_pow_eq_zero {p : ℕ} [Fact p.Prime] [CharP k p] (m : ℕ)
    (hg : g ^ (p ^ m) = 1) : (single g (1 : k) - 1) ^ (p ^ m) = 0 := by
  have : CharP (MonoidAlgebra k C) p :=
    charP_of_injective_algebraMap (algebraMap k (MonoidAlgebra k C)).injective p
  have he (n : ℕ) : (single g (1 : k) - 1) ^ (p ^ n) = single (g ^ (p ^ n)) 1 - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih, sub_pow_char_of_commute (p := p) (h := Commute.one_right _),
        single_pow, one_pow, one_pow, pow_mul]
  rw [he, hg, ← one_def, sub_self]

theorem finrank_columns (k : Type u) [Field k] (C : Type v) [Group C] [Fintype C] (a : ℕ) :
    finrank k (Fin a → MonoidAlgebra k C) = a * Fintype.card C := by
  rw [finrank_pi_fintype]
  simp [(MonoidAlgebra.coeffLinearEquiv k).finrank_eq, finrank_finsupp_self]

theorem finrank_cyclic_layers_le [Fintype C] [Fintype H] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hs : Function.Surjective f) (hk : f.ker ≤ Subgroup.zpowers g)
    {b n m a : ℕ} (hg : g ^ (p ^ m) = 1) (hm : b + n + 1 = p ^ m)
    (hd : Fintype.card C = p ^ m * Fintype.card H)
    (X Y W : Submodule k (Fin a → MonoidAlgebra k C)) (hx : X ≤ W)
    (hy : Y.map (columnMulRight a (single g (1 : k) - 1) ^ b) ≤ W)
    (hw : ∀ x ∈ W, ∀ z, (fun i => x i * z) ∈ W) :
    (n + 1) * finrank k (Y.map (quotientColumns f k a)) +
      b * finrank k (X.map (quotientColumns f k a)) ≤ finrank k W := by
  let Z := columnMulRight a (single g (1 : k) - 1)
  have hz : Z ^ (b + n + 1) = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    rw [hm, columnMulRight_pow, single_sub_pow_eq_zero g m hg, mul_zero]
    rfl
  refine finrank_two_quotients_le Z _ X Y W hz ?_ ?_ hx hy ?_
  · rw [finrank_columns, finrank_columns, hd, hm, Nat.mul_left_comm]
  · intro x he
    choose y hy using fun i => exists_mul_difference_of_kernel f g hs hk (x i)
      (congrFun (mem_ker.mp he) i)
    exact ⟨y, funext fun i => (hy i).symm⟩
  · intro j x h
    rw [show (Z ^ j) x = fun i => x i * (single g 1 - 1) ^ j from
      funext (columnMulRight_pow _ _ _ _)]
    exact hw x h _

end B0188
