module

public import B0193.Arithmetic.PlaneCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

public section

namespace B0193

open Submodule

private theorem intersection_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {A B : Submodule K V} (hd : Disjoint A B) {x : V} (ha : x ∈ A) (hb : x ∈ B) :
    x = 0 := by
  have hh : x ∈ A ⊓ B := ⟨ha, hb⟩
  rw [hd.eq_bot] at hh
  exact hh

theorem subgroup_projections : Statements.SubgroupProjections := by
  classical
  intro p d hp G ι _ _ π I hn
  let R := PadicInt p
  let K := Padic p
  let V := Fin (d + 2) → R
  let F : V → Fin (d + 2) → K := fun z j => (z j : K)
  let a := fun g => (π g).toAdd
  have hzero (g : G) (hg : F (a g) = 0) : π g = 1 := by
    apply Multiplicative.toAdd.injective
    funext j
    exact PadicInt.coe_eq_zero.mp (congrFun hg j)
  choose x hx nx using hn
  let L := fun i => span K {F (a (x i))}
  have dx (i : ι) : Module.finrank K (L i) = 1 :=
    finrank_span_singleton (fun h => nx i (hzero (x i) h))
  have pick (i : ι) : ∃ y ∈ I i, F (a y) ∉ L i ∨ ∀ g ∈ I i, F (a g) ∈ L i := by
    by_cases h : ∀ g ∈ I i, F (a g) ∈ L i
    · exact ⟨x i, hx i, Or.inr h⟩
    obtain ⟨y, h'⟩ := not_forall.mp h
    obtain ⟨hy, hv⟩ := not_imp.mp h'
    exact ⟨y, hy, Or.inl hv⟩
  choose y hy ey using pick
  let H := fun i => span K {F (a (y i))}
  let P := fun i => L i ⊔ H i
  have dp (i : ι) : Module.finrank K (P i) ≤ 2 := by
    refine ((L i).finrank_add_le_finrank_add_finrank (H i)).trans ?_
    rw [dx]
    by_cases he : F (a (y i)) = 0
    · have h₀ : H i = ⊥ := by
        unfold H
        rw [he]
        simp
      have h₁ : Module.finrank K (H i) = 0 := by
        rw [h₀, finrank_bot]
      rw [h₁]
      decide
    · exact le_of_eq (congrArg (1 + ·) (show Module.finrank K (H i) = 1 from
        finrank_span_singleton he))
  refine ⟨Set.range L ∪ Set.range P, (Set.finite_range L).union (Set.finite_range P), ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [dx]
      decide
    · exact dp i
  intro b v U W q hu hw
  have tail_mem (z : V) (hz : z ∈ span R (Set.range fun i : Fin d => b i.succ.succ)) :
      F z ∈ U := by
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨i, rfl⟩ := h
      exact subset_span (Set.mem_range_self i)
    | zero => exact U.zero_mem
    | add z t _ _ h k => exact U.add_mem h k
    | smul r z _ h => exact U.smul_mem (r : K) h
  have fst_mem (g : G) (h : (q g).1.toAdd = 0) : F (a g) ∈ W := by
    change b.coord 0 (a g) = 0 at h
    obtain ⟨z, hz, he⟩ := basis_expansion b (a g)
    rw [h, zero_smul, zero_add] at he
    rw [he]
    exact mem_sup.mpr ⟨F z, tail_mem z hz, _, mem_span_singleton.mpr
      ⟨(b.coord 1 (a g) : K), rfl⟩, add_comm _ _⟩
  intro i
  have hd := hw (L i) (Or.inl (Set.mem_range_self i)) (dx i)
  have hl : F (a (x i)) ∈ L i := mem_span_singleton_self _
  have h₀ : (q (x i)).1.toAdd ≠ 0 := by
    intro h
    exact nx i (hzero _ (intersection_zero hd (fst_mem _ h) hl))
  refine ⟨x i, hx i, h₀, ?_⟩
  rcases ey i with h | h
  · right
    refine ⟨y i, hy i, ?_⟩
    intro he
    let s := b.coord 0 (a (x i))
    let t := b.coord 0 (a (y i))
    let z := s • a (y i) - t • a (x i)
    have h₁ : b.coord 0 z = 0 := by
      unfold z
      rw [map_sub, map_smul, map_smul]
      exact sub_eq_zero.mpr (mul_comm s t)
    have h₂ : b.coord 1 z = 0 := by
      unfold z
      rw [map_sub, map_smul, map_smul]
      exact he
    have hz : F z ∈ U := by
      obtain ⟨w, hw', eq⟩ := basis_expansion b z
      rw [h₁, h₂, zero_smul, zero_smul, zero_add, zero_add] at eq
      rw [eq]
      exact tail_mem _ hw'
    have hP : F z ∈ P i :=
      (P i).sub_mem ((P i).smul_mem (s : K) ((show H i ≤ P i from le_sup_right)
        (mem_span_singleton_self _)))
        ((P i).smul_mem (t : K) ((show L i ≤ P i from le_sup_left) hl))
    have heq : (s : K) • F (a (y i)) - (t : K) • F (a (x i)) = 0 :=
      intersection_zero (hu (P i) (Or.inr (Set.mem_range_self i))) hz hP
    apply h
    apply ((L i).smul_mem_iff (PadicInt.coe_ne_zero.mpr (show s ≠ 0 from h₀))).mp
    rw [sub_eq_zero.mp heq]
    exact (L i).smul_mem _ hl
  · left
    intro g hg hg'
    exact hzero _ (intersection_zero hd (fst_mem g hg') (h g hg))

end B0193
