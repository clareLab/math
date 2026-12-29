module

public import B0188.ProP.AdjoinedRank
public import B0188.ProP.SectionVanishing

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module Filter

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c)
  {ι : Type w}

local notation "A" => completedGroupAlgebra G k

variable (P : Set (Fin a → completedGroupAlgebra G k))

def augmentationSpan : Submodule k (Fin a → A) :=
  Submodule.span k {z | ∃ x ∈ P, ∃ g : G, z = fun i => x i * (groupElement k g - 1)}

def closedAugmentationSpan : Submodule k (Fin a → A) :=
  ⨅ U : OpenNormalSubgroup G, ((augmentationSpan P).map (projectedColumn U k a)).comap
    (projectedColumn U k a)

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem mem_closedAugmentationSpan {y : Fin a → A} :
    y ∈ closedAugmentationSpan P ↔ ∀ U, projectedColumn U k a y ∈
      (augmentationSpan P).map (projectedColumn U k a) :=
  Submodule.mem_iInf _

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem augmentationSpan_le : augmentationSpan P ≤ closedAugmentationSpan P := by
  intro y hy
  exact (mem_closedAugmentationSpan P).mpr fun _ => ⟨y, hy, rfl⟩

theorem linearLimit_mem_of_forall {Y : Type*} [AddCommGroup Y] [Module k Y]
    [FiniteDimensional k Y] (φ : Dual k (ι → k)) (x : ι → Y) (W : Submodule k Y)
    (hx : ∀ i, x i ∈ W) : linearLimit φ x ∈ W := by
  rw [← Submodule.Quotient.mk_eq_zero W, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  change (f.comp W.mkQ) (linearLimit φ x) = 0
  rw [dual_linearLimit]
  have he (i : ι) : W.mkQ (x i) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hx i)
  simp only [LinearMap.comp_apply, he, map_zero]
  exact map_zero φ

theorem completedLimit_mem_closedAugmentationSpan (φ : Dual k (ι → k))
    (y : ι → Fin a → A) (hy : ∀ i, y i ∈ augmentationSpan P) :
    (fun j => completedLimit φ (fun i => y i j)) ∈ closedAugmentationSpan P := by
  apply (mem_closedAugmentationSpan P).mpr
  intro U
  change (fun j => quotientEvaluation k U (completedLimit φ (fun i => y i j))) ∈ _
  rw [completedLimit_apply]
  exact linearLimit_mem_of_forall φ _ _ fun i => ⟨y i, hy i, rfl⟩

variable [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {Q : Type*} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f} [CompactSpace f.ker]
  {hp : (p : k) ∈ (⊥ : Ideal k)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}
  (D : FoxDerivatives f t he hp hG b)

theorem mem_closedAugmentationSpan_of_deriv (y : Fin a → A)
    (hy : ∀ i, D.proj (y i) = 0) (hd : ∀ x, (fun i => D.deriv x (y i)) ∈ P) :
    y ∈ closedAugmentationSpan P := by
  classical
  apply (mem_closedAugmentationSpan P).mpr
  intro U
  let J := (b.converges (subgroupIntersection f.ker U)).toFinset
  let z := fun x i => D.deriv x (y i) * (groupElement k (b.generators x).val - 1)
  have hz : ∀ x, z x ∈ augmentationSpan P := fun x =>
    Submodule.subset_span ⟨_, hd x, (b.generators x).val, rfl⟩
  refine ⟨∑ x ∈ J, z x, Submodule.sum_mem _ (fun x _ => hz x), funext fun i => ?_⟩
  have hh := D.expansion U J (fun x hx => by
    unfold J; rw [Set.Finite.mem_toFinset]; exact hx) (y i)
  rw [hy, zero_add] at hh
  change quotientEvaluation k U ((∑ x ∈ J, z x) i) = _
  rw [Finset.sum_apply]
  exact hh.symm

end B0188
