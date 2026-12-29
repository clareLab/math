module

public import B0184.Finite.Law
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {ι R : Type} [Fintype ι] [Fintype R]

theorem isCompact_laws (ι : Type) [Fintype ι] : IsCompact {μ : ι → ℝ | IsLaw μ} := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1))
  · have h : {μ : ι → ℝ | IsLaw μ} =
        Set.Ici 0 ∩ {μ | ∑ i, μ i = (1 : ℝ)} := by
      ext μ
      rfl
    rw [h]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  · intro μ hμ
    refine ⟨hμ.1, fun i => ?_⟩
    change μ i ≤ 1
    rw [← hμ.2]
    exact single_le_sum (fun j _ => hμ.1 j) (mem_univ i)

theorem convex_representation {S : Set (R → ℝ)} {x : R → ℝ} (hx : x ∈ convexHull ℝ S) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → R → ℝ),
      Fintype.card ι ≤ Fintype.card R + 1 ∧ IsLaw w ∧
      (∀ i, z i ∈ S) ∧ ∑ i, w i • z i = x := by
  obtain ⟨I, f, z, w, hz, hi, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  refine ⟨I, f, w, z, hi.card_le_finrank_succ.trans ?_, ⟨fun i => (hw i).le, hs⟩,
    fun i => hz (Set.mem_range_self _), he⟩
  exact Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq (Module.finrank_pi ℝ)) _

theorem compact_convexHull {S : Set (R → ℝ)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let W := fun n => {w : Fin n → ℝ // IsLaw w}
  let F := fun (n : ℕ) (u : W n × (Fin n → S)) =>
    ∑ i, u.1.val i • (u.2 i).val
  have hc : ∀ n : ℕ, IsCompact (Set.range (F n)) := by
    intro n
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let _ : CompactSpace (W n) := isCompact_iff_compactSpace.mp (isCompact_laws _)
    apply isCompact_range
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have he : convexHull ℝ S =
      ⋃ n ∈ range (Fintype.card R + 2), Set.range (F n) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, mem_range, exists_prop]
    constructor
    · intro hx
      obtain ⟨I, f, w, z, hi, hw, hz, h⟩ := convex_representation hx
      let e := (Fintype.equivFin I).symm
      have hw' : IsLaw (fun i => w (e i)) :=
        ⟨fun i => hw.1 _, (Equiv.sum_comp e w).trans hw.2⟩
      refine ⟨Fintype.card I, by omega, (⟨_, hw'⟩, fun i => ⟨_, hz (e i)⟩), ?_⟩
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans h
    · rintro ⟨n, _, u, rfl⟩
      exact mem_convexHull_of_exists_fintype u.1.val (fun i => (u.2 i).val)
        u.1.property.1 u.1.property.2 (fun i => (u.2 i).property) rfl
  rw [he]
  exact (finite_toSet _).isCompact_biUnion (fun n _ => hc n)

end B0184
