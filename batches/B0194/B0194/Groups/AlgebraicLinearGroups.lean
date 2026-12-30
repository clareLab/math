module

public import B0194.Groups.ProjectiveStabilizers
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public noncomputable section

namespace B0194

universe u v w z

theorem finite_order_of_algebraic_entries {F : Type v} [Field F] [Finite F]
    {k : Type u} [Field k] [Algebra F k] {ι : Type w} [Fintype ι] [DecidableEq ι]
    (x : Matrix.GeneralLinearGroup ι k) (h : ∀ i j, IsAlgebraic F (x.val i j)) :
    IsOfFinOrder x := by
  let c : ι × ι → k := fun a => x.val a.1 a.2
  let R := Algebra.adjoin F (Set.range c)
  have : Module.Finite F R := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range c) ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (h i j).isIntegral
  have : Finite R := Module.finite_of_finite F
  have hp (n : ℕ) (i j : ι) : (x ^ n).val i j ∈ R := by
    induction n generalizing i j with
    | zero =>
      rw [pow_zero, Units.val_one, Matrix.one_apply]
      split
      · exact R.one_mem
      exact R.zero_mem
    | succ n ih =>
      rw [pow_succ, Units.val_mul, Matrix.mul_apply]
      exact R.sum_mem fun t _ => R.mul_mem (ih i t) (Algebra.subset_adjoin ⟨(t, j), rfl⟩)
  let f : ℕ → ι → ι → R := fun n i j => ⟨_, hp n i j⟩
  by_contra hn
  have hi : Function.Injective f := by
    intro m n e
    apply (injective_pow_iff_not_isOfFinOrder.mpr hn)
    apply Units.ext
    exact Matrix.ext fun i j => congrArg (fun w : ι → ι → R => (w i j).val) e
  have : Finite ℕ := Finite.of_injective f hi
  exact not_finite ℕ

theorem finite_order_projective_of_algebraic (F : Type v) [Field F] [Finite F]
    {k : Type u} [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (x : Matrix.GeneralLinearGroup ι k ⧸ Subgroup.center (Matrix.GeneralLinearGroup ι k)) :
    IsOfFinOrder x := by
  let q := QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup ι k))
  obtain ⟨a, rfl⟩ := (show Function.Surjective q from QuotientGroup.mk'_surjective _) x
  exact isOfFinOrder_map q (finite_order_of_algebraic_entries (F := F) a
    fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)

theorem subsingleton_of_algebraic_linear_groups
    {ι κ : Type} [Finite ι] [Finite κ] (k : ι → Type u) (k' : κ → Type w)
    [∀ i, Field (k i)] [∀ j, Field (k' j)]
    (F : ι → Type v) (E : κ → Type z) [∀ i, Field (F i)] [∀ j, Field (E j)]
    [∀ i, Finite (F i)] [∀ j, Finite (E j)]
    [∀ i, Algebra (F i) (k i)] [∀ j, Algebra (E j) (k' j)]
    [∀ i, Algebra.IsAlgebraic (F i) (k i)] [∀ j, Algebra.IsAlgebraic (E j) (k' j)]
    (m : ι → ℕ) (n : κ → ℕ)
    (H : Subgroup (((i : ι) → Matrix.GeneralLinearGroup (Fin (m i)) (k i)) ×
      ((j : κ) → Matrix.GeneralLinearGroup (Fin (n j)) (k' j) ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin (n j)) (k' j)))))
    (ht : IsTorsionFree H) : Subsingleton H := by
  have he (x : H) : x = 1 := by
    apply ht x
    apply isOfFinOrder_subtype
    exact IsOfFinOrder.prod_iff.mpr ⟨IsOfFinOrder.pi fun i =>
      finite_order_of_algebraic_entries (F := F i) _ fun _ _ =>
        Algebra.IsAlgebraic.isAlgebraic _,
      IsOfFinOrder.pi fun j => finite_order_projective_of_algebraic (E j) _⟩
  exact ⟨fun x y => (he x).trans (he y).symm⟩

end B0194
