module

public import B0192.GraphRing.Combination
public import B0192.CrossedProduct.LocalUniqueness
public import B0192.GraphRing.IntegralCharacter
public import B0192.GraphRing.GeneratorElimination

public section

namespace B0192

universe u

open MulAction

theorem isTorsionFreeGroup_subgroup {G : Type*} [Group G] (hg : IsTorsionFreeGroup G)
    (M : Subgroup G) : IsTorsionFreeGroup M := by
  intro g h
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact Subtype.ext (hg g (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, by rw [← Subgroup.coe_pow, he, Subgroup.coe_one]⟩))

namespace CrossedProduct

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)

theorem hasUniqueLinnell_of_fg_tree (hg : IsTorsionFreeGroup G)
    (h : ∀ M : Subgroup G, M.FG → ∃ (T : TreeAction M) (N : Subgroup M),
      N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N ∧
        ∀ v : T.V, ∃ V : DivRep ((X.restrict M).sub (stabilizer M v)),
          (X.restrict M).IsLinnell _ V) : X.HasUniqueLinnell := by
  apply X.hasUniqueLinnell_of_fg
  intro M hm
  obtain ⟨T, N, hn, hf, hi, hV⟩ := h M hm
  choose i hv using hV
  exact (graphDescent M K T N (X.restrict M) i (isTorsionFreeGroup_subgroup hg M) hi hv).1

theorem hasUniqueLinnell_of_locally_virtually_indicable (hg : IsTorsionFreeGroup G)
    (hl : ∀ M : Subgroup G, M.FG → ∃ N : Subgroup M,
      N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N)
    (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
    (hi : ∀ v, X.IsLinnell _ (i v)) : X.HasUniqueLinnell := by
  apply X.hasUniqueLinnell_of_fg_tree hg
  intro M hm
  obtain ⟨N, hn, hf, hu⟩ := hl M hm
  exact ⟨T.restrict M, N, hn, hf, hu, fun v =>
    ⟨_, X.isLinnell_restrictVertex M T i hi v⟩⟩

theorem hasUniqueLinnell_of_free_by_cyclic_vertices (hg : IsTorsionFreeGroup G)
    (h : ∀ M : Subgroup G, M.FG → ∃ (T : TreeAction M) (N : Subgroup M),
      N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N ∧
        ∀ v : T.V, ∃ (χ : stabilizer M v →* Multiplicative ℤ) (ι : Type u)
          (f : χ.ker →* FreeGroup ι), Function.Injective f) : X.HasUniqueLinnell := by
  apply X.hasUniqueLinnell_of_fg_tree hg
  intro M hm
  obtain ⟨T, N, hn, hf, hi, hv⟩ := h M hm
  refine ⟨T, N, hn, hf, hi, fun v => ?_⟩
  obtain ⟨χ, ι, f, hfi⟩ := hv v
  have hh := isHughesFreeEmbeddable_of_character χ
    (isLewin_of_injective_freeGroup f hfi).isHughesFreeEmbeddable
  obtain ⟨D, hd⟩ := (X.restrict M).hasHughesFree_of_restrict _ (hh.2 K _)
  exact ⟨D, (X.restrict M).isLinnell_of_isHughesFree hd⟩

end CrossedProduct

end B0192
