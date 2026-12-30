module

public import B0194.Rank.CoamenableSelection
public import B0194.Rank.IndicableProducts

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped Classical

variable {G : Type*} [Group G]

theorem IsAmenable.coamenable_bot (h : IsAmenable G) : IsCoamenable (⊥ : Subgroup G) := by
  intro S η hη
  obtain ⟨P, hp, hs⟩ := h S η hη
  let q := fun g : G => (g : G ⧸ (⊥ : Subgroup G))
  have hi : Function.Injective q := by
    intro a b he
    exact inv_mul_eq_one.mp (QuotientGroup.eq.mp he)
  refine ⟨P.image q, hp.image _, fun s h' => ?_⟩
  have e : (P.image q).image (s • ·) = (P.image (s * ·)).image q := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  rw [e, ← Finset.image_symmDiff _ _ hi, Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ hi]
  exact hs s h'

theorem IsAmenable.exists_finite_support (h : IsAmenable G)
    {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))
    (hx : 0 < dim (projectedKernel A B)) :
    ∃ x ∈ (projectedKernel A B).1, x ≠ 0 ∧ (Function.support (x : κ × G → ℂ)).Finite := by
  let H : Subgroup G := ⊥
  let S := Finset.univ.biUnion fun p : ι × (κ ⊕ μ) => (fromCols A B p.1 p.2).coeff.support
  have hs : ∀ i j, ∀ g ∈ (fromCols A B i j).coeff.support, g ∈ S :=
    fun i j _ hg => Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hg⟩
  obtain ⟨P, hp, he⟩ := exists_small_boundary h.coamenable_bot S (Fintype.card ι) (half_pos hx)
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ H → G, ∀ x, ((c x : G) : G ⧸ H) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  let Y := projectedKernel (cosetCompression c hc P S A) (cosetCompression c hc P S B)
  obtain ⟨hy, hy'⟩ := compressed_projectedKernel c hc P S A B hs
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hp.card_pos
  have hd : 0 < dim Y := by
    unfold Y
    linarith [mul_pos hn hx]
  have hne : ∃ y ∈ Y.1, y ≠ 0 := by
    by_contra! hz
    have hb : Y.1 = ⊥ := eq_bot_iff.mpr fun y hy => (Submodule.mem_bot _).mpr (hz y hy)
    rw [dim, hb, vnDim_bot] at hd
    exact lt_irrefl _ hd
  obtain ⟨y, hY, hny⟩ := hne
  refine ⟨cosetExtend c hc P κ y, hy hY, fun hz => hny ?_, ?_⟩
  · rw [← cosetRestrict_cosetExtend c hc P κ y, hz, map_zero]
  · refine (Set.finite_range (cosetEmbedding c P κ)).subset fun q hq => ?_
    by_contra hn'
    exact hq (l2Extend_apply_of_not_mem _ (cosetEmbedding_injective c hc P κ) y q
      fun b hb => hn' ⟨b, hb⟩)

theorem scalar_kernel_eq (a : MonoidAlgebra ℂ G) :
    (projectedKernel (fun _ _ : Fin 1 => a)
      (0 : Mat (MonoidAlgebra ℂ G) 1 1)).1 =
        (convolveCLM (fun _ _ : Fin 1 => a)).ker := by
  ext x
  erw [mem_projectedKernel_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have he : closedRange (0 : Mat (MonoidAlgebra ℂ G) 1 1) = ⊥ := by
    apply bot_unique
    rw [le_iff, val_bot]
    refine Submodule.topologicalClosure_minimal _ ?_ (by
      rw [Submodule.bot_coe]
      exact isClosed_singleton)
    rintro _ ⟨y, rfl⟩
    exact (Submodule.mem_bot _).mpr (convolveCLM_zero y)
  rw [he, val_bot, Submodule.mem_bot]

theorem IsAmenable.scalar_rank [NoZeroDivisors (MonoidAlgebra ℂ G)] (h : IsAmenable G)
    {a : MonoidAlgebra ℂ G} (ha : a ≠ 0) : vnRank (fun _ _ : Fin 1 => a) = 1 := by
  let A : Mat (MonoidAlgebra ℂ G) 1 1 := fun _ _ => a
  have he := vnRank_add_vnDim_ker A
  rw [Nat.cast_one] at he
  suffices vnDim (convolveCLM A).ker = 0 by rwa [this, add_zero] at he
  refine le_antisymm ?_ (vnDim_nonneg _)
  by_contra! hp
  unfold A at hp
  rw [← scalar_kernel_eq a] at hp
  obtain ⟨x, hx, hn, hf⟩ := h.exists_finite_support _ _ hp
  rw [scalar_kernel_eq] at hx
  obtain ⟨c, hc⟩ := exists_column x hf
  have hx' : markedColumn (MonoidHom.id G) c = x := by
    refine lp.ext (funext fun ⟨j, g⟩ => ?_)
    rw [markedColumn_apply, coeff_id, hc]
  have hv := convolveCLM_markedColumn (q := MonoidHom.id G) A c
  rw [show A.map (MonoidAlgebra.mapDomain (MonoidHom.id G)) = A from
    Matrix.ext fun i j => coeff_id _, hx', show convolveCLM A x = 0 from hx] at hv
  have hz : a * c 0 = 0 := by
    apply MonoidAlgebra.coeff_injective
    ext g
    have hh := markedColumn_apply (q := MonoidHom.id G) (A *ᵥ c) 0 g
    rw [← hv, coeff_id] at hh
    simpa [A, mulVec, dotProduct] using hh.symm
  have hc0 := (eq_zero_or_eq_zero_of_mul_eq_zero hz).resolve_left ha
  apply hn
  refine lp.ext (funext fun ⟨j, g⟩ => ?_)
  rw [← hc, Subsingleton.elim j 0, hc0]
  rfl

end B0194
