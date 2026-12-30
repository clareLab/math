module

public import B0194.Rank.AmenableReflection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace Matrix
open scoped Classical

universe u

variable {G H : Type u} [Group G] [Group H] {d : ℕ}

theorem RankDenominator.of_finiteIndex (L : Subgroup G) [L.FiniteIndex]
    (hd : RankDenominator L d) : RankDenominator G (d * L.index) := by
  let := L.fintypeQuotientOfFiniteIndex
  intro m n A
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ L → G, ∀ x, ((c x : G) : G ⧸ L) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  let P : Finset (G ⧸ L) := Finset.univ
  let S := Finset.univ.biUnion fun p : Fin m × Fin n => (A p.1 p.2).coeff.support
  have hs : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S :=
    fun i j _ hg => Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hg⟩
  have hb : cosetBoundary L S P = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact (Finset.mem_filter.mp hx).2 fun _ _ => Finset.mem_univ _
  obtain ⟨hl, hu⟩ := compress_vnRank_bounds c hc A S hs P
  rw [hb, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hu
  have he : L.index = P.card := by
    rw [Subgroup.index, Nat.card_eq_fintype_card, Finset.card_univ]
  rw [Nat.cast_mul, mul_assoc, he, le_antisymm hl hu]
  exact hd.matrix _

variable {κ : Type u} [Fintype κ] (L : Subgroup G) [L.FiniteIndex]

theorem le_of_finite_support_of_finiteIndex (ha : IsAmenable L) {X Y : InvariantSubspace κ G}
    (hx : IsPP X) (hy : Y ≤ X)
    (hf : ∀ x ∈ X.1, (Function.support (x : κ × G → ℂ)).Finite → x ∈ Y.1) : X ≤ Y := by
  let := L.fintypeQuotientOfFiniteIndex
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ L → G, ∀ x, ((c x : G) : G ⧸ L) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  let P : Finset (G ⧸ L) := Finset.univ
  have hp (x) : x ∈ P := Finset.mem_univ _
  have hx' : IsPP (cosetSpace c hc P hp X) := by
    obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
    exact cosetSpace_projectedKernel c hc P hp A B
  refine (cosetSpace_le_iff c hc P hp _ _).mp (ha.le_of_finite_support hx'
    ((cosetSpace_le_iff c hc P hp _ _).mpr hy) ?_)
  intro x hm hs
  change cosetExtend c hc P κ x ∈ Y.1
  refine hf _ hm ((hs.image (cosetEmbedding c P κ)).subset fun q hq => ?_)
  by_cases h : q ∈ Set.range (cosetEmbedding c P κ)
  · obtain ⟨p, rfl⟩ := h
    exact ⟨p, fun hz => hq ((l2Extend_apply_self _ (cosetEmbedding_injective c hc P κ) x p).trans
      hz), rfl⟩
  · exact (hq (l2Extend_apply_of_not_mem _ (cosetEmbedding_injective c hc P κ) x q
      fun b hb => h ⟨b, hb⟩)).elim

theorem ppClosure_induced_of_finiteIndex (ha : IsAmenable L)
    (hd : RankDenominator L d) (hp : 0 < d) {i : H →* G} (hi : Function.Injective i)
    (X : InvariantSubspace κ H) (hx : PPClosure (induced hi X)) : PPClosure X := by
  have hd' := RankDenominator.of_finiteIndex L hd
  have hp' : 0 < d * L.index := Nat.mul_pos hp L.index_pos
  have he : X = selection X 1 := by
    refine le_antisymm (le_of_induced_le hi (le_of_finite_support_of_finiteIndex L ha
      (hx.isPP hd' hp') (induced_mono hi (selection_one_le X)) ?_)) (selection_one_le X)
    intro x hm hf g
    apply mem_selection_one_of_finite_support X (hm g)
    have h : Function.Injective fun q : κ × H => (q.1, i q.2 * g) := by
      intro a b hab
      obtain ⟨hl, hr⟩ := Prod.ext_iff.mp hab
      exact Prod.ext hl (hi (mul_right_cancel hr))
    exact hf.preimage h.injOn
  rw [he]
  exact selection_mem _ _

end B0194
