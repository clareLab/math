module

public import B0192.CrossedProduct.FoxExactness

public section

namespace B0192

open MonoidAlgebra

variable {ι k G M : Type*} [Field k] [Group G] [AddCommGroup M]
  [Module (MonoidAlgebra k G) M]

theorem fox_derivative_pow {p : FreeGroup ι →* G} {d : FreeGroup ι → M}
    (h1 : d 1 = 0) (hd : ∀ a b, d (a * b) = d a + of k G (p a) • d b)
    (w : FreeGroup ι) (n : ℕ) :
    d (w ^ n) = ∑ i ∈ Finset.range n, of k G (p w ^ i) • d w := by
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, hd, ih, map_pow, Finset.sum_range_succ]

variable (p : FreeGroup ι →* G) (v : Module.Basis ι (MonoidAlgebra k G) M)

theorem mem_range_boundary_iff (hs : Function.Surjective p)
    (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (hv : ∀ i, δ (v i) = of k G (p (FreeGroup.of i)) - 1) (x : MonoidAlgebra k G) :
    x ∈ δ.range ↔ MonoidAlgebra.lift k k G 1 x = 0 := by
  let ε := MonoidAlgebra.lift k k G 1
  constructor
  · rintro ⟨y, rfl⟩
    change ε (δ y) = 0
    rw [← v.linearCombination_repr y, Finsupp.linearCombination_apply, map_finsuppSum,
      map_finsuppSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only
    rw [map_smul, hv, smul_eq_mul, map_mul, map_sub, map_one]
    rw [show ε (of k G (p (FreeGroup.of i))) = 1 from lift_of _ _, sub_self, mul_zero]
  · intro hx
    obtain ⟨d, h1, ho, hd⟩ := exists_fox_derivative (k := k) p v
    have hh (z : MonoidAlgebra k G) : z - ε z • (1 : MonoidAlgebra k G) ∈ δ.range := by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y h₁ h₂ =>
        rw [map_add, add_smul, add_sub_add_comm]
        exact δ.range.add_mem h₁ h₂
      | single g a =>
        obtain ⟨u, rfl⟩ := hs g
        have h : of k G (p u) - 1 ∈ δ.range :=
          ⟨d u, boundary_fox_derivative p v δ hv d h1 ho hd u⟩
        have he : ε (single (p u) a) = a := by simp [ε]
        rw [he, show single (p u) a = a • of k G (p u) by simp [of_apply, smul_single],
          ← smul_sub]
        exact (δ.range.restrictScalars k).smul_mem _ h
    have hz := hh x
    change ε x = 0 at hx
    rwa [hx, zero_smul, sub_zero] at hz

variable [Module k M] [IsScalarTower k (MonoidAlgebra k G) M]

theorem exists_power_boundary (hs : Function.Surjective p) {w : FreeGroup ι} {n : ℕ}
    (hp : p.ker = Subgroup.normalClosure {w ^ n}) :
    ∃ (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G) (d : FreeGroup ι → M),
      (∀ i, δ (v i) = of k G (p (FreeGroup.of i)) - 1) ∧
      (∀ i, d (FreeGroup.of i) = v i) ∧
      (∀ x y, d (x * y) = d x + of k G (p x) • d y) ∧
      (∀ x, x ∈ δ.range ↔ MonoidAlgebra.lift k k G 1 x = 0) ∧
      δ.ker = Submodule.span (MonoidAlgebra k G)
        {∑ i ∈ Finset.range n, of k G (p w ^ i) • d w} := by
  let δ := v.constr k (fun i => of k G (p (FreeGroup.of i)) - 1)
  have hv (i) : δ (v i) = of k G (p (FreeGroup.of i)) - 1 := v.constr_basis _ _ i
  obtain ⟨d, h1, ho, hd⟩ := exists_fox_derivative (k := k) p v
  refine ⟨δ, d, hv, ho, hd, mem_range_boundary_iff p v hs δ hv, ?_⟩
  rw [ker_boundary_eq_span p v δ hv d h1 ho hd hs hp, Set.image_singleton,
    fox_derivative_pow h1 hd]

end B0192
