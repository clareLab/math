module

public import B0193.Algebra.IntegralAction
public import B0193.Algebra.AugmentationSubmodule
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology Pointwise
open Submodule

theorem cyclotomic_relations : Statements.CyclotomicRelations := by
  intro p d hp M _ _ _ _ _ _ _ _ _ ρ hc _ u h r t hu ht n D
  let R := Series p (d + 2)
  have : CompactSpace (Series p (d + 2)) :=
    inferInstanceAs (CompactSpace ((Fin (d + 2) →₀ ℕ) → PadicInt p))
  let v : Fin (d + 1) → Fin (d + 2) → PadicInt p := Fin.cons ((p ^ (n + 1)) • h) u
  let w : Fin (d + 1) → R := Fin.cons (t ^ (p ^ (n + 1))) r
  let P := cyclotomicValue p n t
  let Q := ∑ j ∈ Finset.range p, ρ (.ofAdd h) ^ (p ^ n * j)
  let J := Ideal.span (Set.range fun i => r i - 1)
  let T := (⊤ : Submodule R M)
  have hw (i : Fin (d + 1)) (x : M) : ρ (.ofAdd (v i)) x = w i • x := by
    refine Fin.cases ?_ (fun j => hu j x) i
    exact scalar_action_power ρ h t ht (p ^ (n + 1)) x
  have he := (augmentation_submodule p (d + 2) R M ρ hc _ v w hw).2
  have hv : Set.range v = Set.range u ∪ {(p ^ (n + 1)) • h} := by
    rw [Set.union_comm, Set.singleton_union, Fin.range_cons]
  have hw' : (fun i => w i - 1) =
      Fin.cons (t ^ (p ^ (n + 1)) - 1) (fun i => r i - 1) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hv, hw', Fin.range_cons, Ideal.span_insert] at he
  have hq (x : M) : Q x = P • x := by
    unfold Q
    rw [LinearMap.sum_apply]
    unfold P cyclotomicValue
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, ← ofAdd_nsmul]
    exact scalar_action_power ρ h t ht _ _
  have hr : LinearMap.range Q =
      (Ideal.span {P} • T).restrictScalars (PadicInt p) := by
    rw [ideal_span_singleton_smul]
    ext x
    simp only [LinearMap.mem_range, hq, restrictScalars_mem, mem_smul_pointwise_iff_exists,
      T, mem_top, true_and]
  have hl : Ideal.span {t ^ (p ^ (n + 1)) - 1} ≤ Ideal.span {P} := by
    apply (Ideal.span {P}).span_singleton_le_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨t ^ p ^ n - 1, ?_⟩
    unfold P cyclotomicValue
    rw [pow_succ p, pow_mul t]
    simp only [pow_mul]
    exact (geom_sum_mul _ _).symm
  have hd : D = ((J ⊔ Ideal.span {P}) • T).restrictScalars (PadicInt p) := by
    dsimp only [D, cyclotomicRelations]
    rw [he, hr, ← restrictScalars_sup, ← Submodule.sup_smul, sup_assoc,
      sup_eq_right.mpr (hl.trans le_sup_right)]
  refine ⟨?_, hd⟩
  rw [hd]
  exact (isCompact_of_fg (IsNoetherian.noetherian ((J ⊔ Ideal.span {P}) • T))).isClosed

end B0193
