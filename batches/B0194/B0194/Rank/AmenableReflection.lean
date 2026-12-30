module

public import B0194.Rank.AmenableKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace Matrix
open scoped Classical

universe u

variable {G H : Type u} [Group G] [Group H] {κ : Type u} [Fintype κ]

theorem IsAmenable.le_of_finite_support (ha : IsAmenable G) {X Y : InvariantSubspace κ G}
    (hx : IsPP X) (hy : Y ≤ X)
    (hf : ∀ x ∈ X.1, (Function.support (x : κ × G → ℂ)).Finite → x ∈ Y.1) : X ≤ Y := by
  obtain ⟨ι, μ, _, _, A, B, rfl⟩ := hx
  apply (eq_of_le_of_dim_le _ _ hy _).ge
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let K : Subgroup G := ⊥
  let S := Finset.univ.biUnion fun p : ι × (κ ⊕ μ) => (fromCols A B p.1 p.2).coeff.support
  have hs : ∀ i j, ∀ g ∈ (fromCols A B i j).coeff.support, g ∈ S :=
    fun i j _ hg => Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hg⟩
  obtain ⟨P, hp, he⟩ := exists_small_boundary ha.coamenable_bot S (Fintype.card ι) hε
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ K → G, ∀ x, ((c x : G) : G ⧸ K) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  obtain ⟨hz, hz'⟩ := compressed_projectedKernel c hc P S A B hs
  have hl : projectedKernel (cosetCompression c hc P S A) (cosetCompression c hc P S B) ≤
      cosetSection c hc P Y := by
    intro x h
    change cosetExtend c hc P κ x ∈ Y.1
    refine hf _ (hz h) ((Set.finite_range (cosetEmbedding c P κ)).subset fun q hq => ?_)
    by_contra hn
    exact hq (l2Extend_apply_of_not_mem _ (cosetEmbedding_injective c hc P κ) x q
      fun b hb => hn ⟨b, hb⟩)
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hp.card_pos
  have hu := (isDimension.mono hl).trans (dim_cosetSection_le c hc P Y)
  exact le_of_mul_le_mul_left (by linarith) hn

theorem selection_one_le (W : InvariantSubspace κ H) : selection W 1 ≤ W := by
  have h := objective_le W 1 IsPP.bot.closure
  rw [inf_bot_eq, one_mul, one_mul] at h
  have he := eq_of_le_of_dim_le (W ⊓ selection W 1) _ inf_le_right (by linarith)
  exact he.ge.trans inf_le_left

theorem mem_selection_one_of_finite_support (W : InvariantSubspace κ H)
    {x : L2 (κ × H)} (hx : x ∈ W.1) (hf : (Function.support (x : κ × H → ℂ)).Finite) :
    x ∈ (selection W 1).1 := by
  obtain ⟨c, hc⟩ := exists_column x hf
  let A : Matrix κ (ULift.{u} Unit) (MonoidAlgebra ℂ H) := fun i _ => c i
  have he (j) : convolveCLM A (lp.single 2 (j, 1) 1) = x := by
    refine lp.ext (funext fun ⟨i, g⟩ => ?_)
    exact (convolveCLM_single_one A j i g).trans (hc i g)
  have hl : closedRange A ≤ W := Submodule.topologicalClosure_minimal _
    (range_le_of_columns (inst := inferInstance) A W (fun j => by rw [he]; exact hx)) W.2.1
  have hp : IsPP (closedRange A) := by
    have hm : mapInv (convolveCLM A) (convolveCLM_commutes A) ⊤ = closedRange A := by
      apply Subtype.ext
      change ((⊤ : InvariantSubspace (ULift.{u} Unit) H).1.map
        (convolveCLM A).toLinearMap).topologicalClosure = _
      rw [val_top, Submodule.map_top]
      rfl
    rw [← hm]
    exact IsPP.top.map A
  have hs : closedRange A ≤ selection W 1 := by
    apply le_selection _ _ hp.closure
    rw [inf_eq_right.mpr hl, one_mul, one_mul]
    linarith [isDimension.mono (inf_le_right : W ⊓ selection W 1 ≤ selection W 1)]
  exact hs (Submodule.le_topologicalClosure _ ⟨_, he ⟨()⟩⟩)

theorem ppClosure_induced_amenable {i : H →* G} (hi : Function.Injective i)
    (ha : IsAmenable G) {d : ℕ} (hd : RankDenominator G d) (hp : 0 < d)
    (X : InvariantSubspace κ H) : PPClosure (induced hi X) ↔ PPClosure X := by
  refine ⟨fun hx => ?_, fun h => h.induce hi⟩
  have he : X = selection X 1 := by
    refine le_antisymm (le_of_induced_le hi (ha.le_of_finite_support (hx.isPP hd hp)
      (induced_mono hi (selection_one_le X)) ?_)) (selection_one_le X)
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
