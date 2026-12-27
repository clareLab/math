module

public import B0073.Statements.Main
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace B0073

open Finset

variable {V A : Type*}

def Joins (ends : A → V × V) (a : A) (u w : V) : Prop :=
  ends a = (u, w) ∨ ends a = (w, u)

theorem Joins.symm {ends : A → V × V} {a : A} {u w : V} (h : Joins ends a u w) :
    Joins ends a w u :=
  Or.symm h

theorem joins_ends (ends : A → V × V) (a : A) : Joins ends a (ends a).1 (ends a).2 :=
  Or.inl rfl

section Divergence

variable [Fintype A] [DecidableEq V] {M : Type*} [AddCommGroup M]

def divergence (ends : A → V × V) (m : A → M) (v : V) : M :=
  ∑ a ∈ univ.filter (fun a => (ends a).2 = v), m a -
    ∑ a ∈ univ.filter (fun a => (ends a).1 = v), m a

def IsCirculation (ends : A → V × V) (m : A → M) : Prop :=
  ∀ v, divergence ends m v = 0

theorem sum_fiber_smul [Fintype V] [Module ℝ M] (g : A → V) (m : A → M) (π : V → ℝ) :
    ∑ v, ∑ a ∈ univ.filter (fun a => g a = v), π v • m a = ∑ a, π (g a) • m a := by
  rw [← Finset.sum_fiberwise univ g (fun a => π (g a) • m a)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2]

theorem sum_potential_smul [Fintype V] [Module ℝ M] (ends : A → V × V) (m : A → M)
    (π : V → ℝ) :
    ∑ a, (π (ends a).2 - π (ends a).1) • m a = ∑ v, π v • divergence ends m v := by
  simp only [divergence, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, sub_smul,
    sum_fiber_smul]

theorem potential_identity [Fintype V] [DecidableEq A] [Module ℝ M] {ends : A → V × V}
    {m : A → M}
    (hm : IsCirculation ends m) (π : V → ℝ) (e : A) :
    (π (ends e).1 - π (ends e).2) • m e =
      ∑ a ∈ univ.erase e, (π (ends a).2 - π (ends a).1) • m a := by
  have h := sum_potential_smul ends m π
  have hm' : ∀ v, divergence ends m v = 0 := hm
  simp only [hm', smul_zero, Finset.sum_const_zero] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)] at h
  rw [eq_neg_of_add_eq_zero_right h, ← neg_smul, neg_sub]

theorem norm_le_of_potential [Fintype V] [DecidableEq A] {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M]
    {ends : A → V × V} {m : A → M} (hm : IsCirculation ends m) (l : A → ℝ) (π : V → ℝ)
    (e : A) (hπ : ∀ a ∈ univ.erase e, |π (ends a).2 - π (ends a).1| ≤ l a)
    (hc : 0 ≤ π (ends e).1 - π (ends e).2) :
    (π (ends e).1 - π (ends e).2) * ‖m e‖ ≤ ∑ a ∈ univ.erase e, l a * ‖m a‖ := by
  have h := congrArg norm (potential_identity hm π e)
  rw [norm_smul, Real.norm_of_nonneg hc] at h
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hπ a ha) (norm_nonneg _)

theorem IsCirculation.map {M' : Type*} [AddCommGroup M'] {ends : A → V × V} {m : A → M}
    (h : IsCirculation ends m) (g : M →+ M') : IsCirculation ends (fun a => g (m a)) := by
  intro v
  have := congrArg g (h v)
  simpa [divergence, map_sub, map_sum] using this

theorem IsCirculation.of_map {M' : Type*} [AddCommGroup M'] {ends : A → V × V} {m : A → M}
    (g : M →+ M') (hg : Function.Injective g) (h : IsCirculation ends (fun a => g (m a))) :
    IsCirculation ends m := by
  intro v
  apply hg
  have := h v
  simpa [divergence, map_sub, map_sum] using this

end Divergence

end B0073
