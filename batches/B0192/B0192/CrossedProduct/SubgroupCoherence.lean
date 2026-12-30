module

public import B0192.CrossedProduct.RowKernel
public import B0192.CrossedProduct.FiniteIndexTransfer

public section

namespace B0192

open MonoidAlgebra

variable {G k : Type*} [Group G] [Ring k]

theorem fg_rowMap_ker_iff (H : Subgroup G) {n : ℕ} (a : Fin n → MonoidAlgebra k H) :
    (rowMap (mapDomainRingHom k H.subtype ∘ a)).ker.FG ↔ (rowMap a).ker.FG := by
  classical
  refine ⟨fun h => ?_, fg_rowMap_ker_of_subgroup H a⟩
  let R := MonoidAlgebra k H
  let S := MonoidAlgebra k G
  let φ := mapDomainRingHom k H.subtype
  let F (x : Fin n → R) := φ ∘ x
  let C : S →+ R := cosetComponent H 1
  let T (x : Fin n → S) := C ∘ x
  have ht (x) : T (F x) = x := funext fun _ => cosetComponent_one H _
  rw [rowMap_ker_eq_span H a] at h
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  apply Submodule.fg_def.mpr
  let W := Submodule.span R (T '' (s : Set (Fin n → S)))
  refine ⟨_, s.finite_toSet.image T, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hs hx
    change T (F y) ∈ (rowMap a).ker
    rwa [ht]
  have hw (x : Fin n → S) (hx : x ∈ Submodule.span S (s : Set (Fin n → S))) (b : S) :
      T (b • x) ∈ W := by
    induction hx using Submodule.span_induction generalizing b with
    | mem x hx =>
      have hh : T x ∈ W := Submodule.subset_span ⟨_, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hs hx
      change T (F y) ∈ W at hh
      rw [ht] at hh
      have hh' : T (b • F y) = C b • y := funext fun _ => cosetComponent_mul H 1 b _
      rw [hh']
      exact W.smul_mem _ hh
    | zero =>
      rw [smul_zero, show T 0 = 0 from funext fun _ => map_zero C]
      exact W.zero_mem
    | add x y _ _ hu hv =>
      rw [smul_add, show ∀ u v, T (u + v) = T u + T v from
        fun _ _ => funext fun _ => map_add C _ _]
      exact W.add_mem (hu b) (hv b)
    | smul a x _ hx => rw [← mul_smul]; exact hx _
  intro x hx
  have hF : F x ∈ Submodule.span S (s : Set (Fin n → S)) := by
    rw [← he]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  have hh := hw _ hF 1
  rwa [one_smul, ht] at hh

theorem isLeftCoherent_groupAlgebra_subgroup (H : Subgroup G)
    (h : IsLeftCoherent (MonoidAlgebra k G)) : IsLeftCoherent (MonoidAlgebra k H) :=
  isLeftCoherent_iff_fg_row.mpr fun _ a =>
    (fg_rowMap_ker_iff H a).mp (isLeftCoherent_iff_fg_row.mp h _ _)

theorem isLeftCoherent_groupAlgebra_finiteIndex_iff (H : Subgroup G) [H.FiniteIndex] :
    IsLeftCoherent (MonoidAlgebra k G) ↔ IsLeftCoherent (MonoidAlgebra k H) :=
  ⟨isLeftCoherent_groupAlgebra_subgroup H, isLeftCoherent_groupAlgebra_of_finiteIndex H⟩

theorem isLeftCoherent_groupAlgebra_iff_fg :
    IsLeftCoherent (MonoidAlgebra k G) ↔ ∀ H : Subgroup G, H.FG →
      IsLeftCoherent (MonoidAlgebra k H) := by
  classical
  refine ⟨fun h H _ => isLeftCoherent_groupAlgebra_subgroup H h, fun h => ?_⟩
  apply isLeftCoherent_iff_fg_row.mpr
  intro n a
  let s := Finset.univ.biUnion fun i => (a i).coeff.support
  let H := Subgroup.closure (s : Set G)
  have hh : H.FG := (Subgroup.fg_iff _).mpr ⟨s, rfl, s.finite_toSet⟩
  let b (i : Fin n) := comapDomain H.subtype H.subtype_injective (a i)
  have he : mapDomainRingHom k H.subtype ∘ b = a := by
    funext i
    apply mapDomain_comapDomain
    intro x hx
    have hm : x ∈ H := Subgroup.subset_closure (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, hx⟩)
    exact ⟨⟨x, hm⟩, rfl⟩
  rw [← he]
  exact (fg_rowMap_ker_iff H b).mpr (isLeftCoherent_iff_fg_row.mp (h H hh) _ _)

end B0192
