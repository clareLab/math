module

public import B0080.Cayley.Rank
public import B0080.Chains.Basic
public import B0080.Kazhdan.Product
public import B0080.Rank.ChainDependence

@[expose] public section

namespace B0080

open Filter Topology Lueck MonoidAlgebra GroupApproximation

theorem entryMatrix_mapDomain {k H H' E I J : Type*} [Field k] [Monoid H] [Monoid H']
    [Fintype E] [DecidableEq I] [DecidableEq J] (f : H → H') (row : E → I) (col : E → J)
    (c : E → MonoidAlgebra k H) :
    (entryMatrix row col c).map (fun x => x.mapDomain f) =
      entryMatrix row col fun e => (c e).mapDomain f := by
  refine Matrix.ext fun i j => ?_
  simp only [entryMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.single_apply,
    mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [mapDomain_zero]

theorem cayley_rank_dependence : Statements.CayleyRankDependence := by
  intro p _ hp2
  have hp : p.Prime := Fact.out
  have : CharP (ZMod p) (Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, ⟨c₁, L₁, -, p₁, -, terms⟩, ⟨c₂, h₂, p₂⟩, -⟩ :=
    (Setting.ofPrime p).exists_counterexample (ZMod p)
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
    rcases r with _ | r
    · exfalso
      have hall : ∀ (H : Subgroup (FreeGroup (Fin 0))) (y : FreeGroup (Fin 0)), y ∈ H := by
        intro H y
        induction y using FreeGroup.induction_on with
        | one => exact H.one_mem
        | of i => exact i.elim0
        | inv_of i _ => exact i.elim0
        | mul x y hx hy => exact H.mul_mem hx hy
      have htop : ∀ H : Subgroup (FreeGroup (Fin 0)), H = ⊤ := fun H =>
        eq_top_iff.mpr fun y _ => hall H y
      have h0 := ge_of_tendsto' h₂ fun j =>
        show (1 : ℝ) ≤ normalizedNullity M (c₂.term j) by
          convert terms j using 2
          exact (htop _).trans (htop _).symm
      norm_num at h0
    · exact ⟨r, rfl⟩
  obtain ⟨G, _, ι, hfg, hT, hι, hchain⟩ := exists_kazhdan_embedding p (FreeGroup (Fin (r + 1)))
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  obtain ⟨D, hD⟩ := exists_monomialDecomposition M
  have hτ : Function.Injective fun m : ℕ => ι (FreeGroup.of 0 ^ (m + 1)) := fun m m' h => by
    have h' := congrArg exponentSum (hι h)
    simp only [exponentSum_pow, Nat.cast_add, Nat.cast_one] at h'
    omega
  have hτ2 : ∀ m : ℕ, ι (FreeGroup.of 0 ^ (m + 1)) * ι (FreeGroup.of 0 ^ (m + 1)) ≠ 1 := by
    intro m h
    rw [← map_mul, ← map_one ι] at h
    have h' := congrArg exponentSum (hι h)
    rw [exponentSum_mul, exponentSum_pow, exponentSum, map_one, toAdd_one] at h'
    omega
  obtain ⟨Λ, hΛgen, hΛinv, hΛ1, hΛp⟩ := exists_symmetric_generators p hp2 _ hτ hτ2
  have hcard : (0 : ℝ) < Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hrank : ∀ H : Subgroup G, H.Normal → (∃ e, H.index = p ^ e) →
      normalizedAdjacencyRank (ZMod p)
        (H.prod (⊥ : Subgroup (HeisenbergGroup (Coordinate (Fin a) (Fin b) D.index))))
        (cayleyGeneratingSet D Λ p hι) =
      1 / 2 + (normalizedRank (M.map fun x => x.mapDomain ι) H + Fintype.card D.index) /
        Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) := by
    intro H _ hHi
    have : H.FiniteIndex := ⟨by
      obtain ⟨e, he⟩ := hHi
      rw [he]
      exact pow_ne_zero _ hp.ne_zero⟩
    classical
    let := Fintype.ofFinite (G ⧸ H)
    have hQ : IsPGroup p (G ⧸ H) := by
      obtain ⟨e, he⟩ := hHi
      exact IsPGroup.of_card he
    have hker : ((QuotientGroup.mk' H).prodMap
        (MonoidHom.id (HeisenbergGroup (Coordinate (Fin a) (Fin b) D.index)))).ker =
        H.prod ⊥ := by
      rw [MonoidHom.ker_prodMap, QuotientGroup.ker_mk', MonoidHom.ker_id]
    have h1 := normalizedRank_ker (k := ZMod p) (QuotientGroup.mk' H)
      (QuotientGroup.mk'_surjective H) (M.map fun x => x.mapDomain ι)
    rw [QuotientGroup.ker_mk'] at h1
    rw [← hker, normalizedAdjacencyRank_cayleyGeneratingSet ι D Λ p (QuotientGroup.mk' H) hι hp2
      (QuotientGroup.mk'_surjective H) hQ hΛp, h1, hD, entryMatrix_mapDomain,
      entryMatrix_mapDomain]
    simp only [mapDomain_single]
  have hnrk₁ := normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁
  have hnrk₂ : ∀ j, normalizedRank (M.map fun x => x.mapDomain ι) (d₁ j ⊓ d₂ j) =
      b - normalizedNullity M (c₁.term j ⊓ c₂.term j) := by
    intro j
    have := hd₁.1 j
    have := hd₂.1 j
    have := hd₁.2.1 j
    have := hd₂.2.1 j
    rw [normalizedRank_map, Subgroup.comap_inf, hc₁, hc₂, normalizedRank_eq_sub, Fintype.card_fin]
  have hν : Tendsto (fun j => normalizedNullity M (c₁.term j ⊓ c₂.term j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun j => normalizedNullity_nonneg _ _) fun j => ?_
    exact Lueck.normalizedNullity_le M inf_le_right
      (exists_relIndex_of_le hp inf_le_right (exists_index_inf hp (p₁ j) (p₂ j)))
  have he₂ : IsResidualChain fun j => d₁ j ⊓ d₂ j := hd₁.inf hd₂
  have hi₂' : ∀ j, ∃ e, (d₁ j ⊓ d₂ j).index = p ^ e := fun j => by
    have := hd₁.1 j
    exact exists_index_inf hp (hi₁ j) (hi₂ j)
  set P := HeisenbergGroup (Coordinate (Fin a) (Fin b) D.index)
  set S := cayleyGeneratingSet D Λ p hι
  have hSne : S.Nonempty := Finset.card_pos.mp <|
    Fintype.card_pos.trans_le (card_le_card_cayleyGeneratingSet D Λ p hι hp.pos)
  have hfin : (insert 1 (S : Set (G × P))).Finite := S.finite_toSet.insert 1
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (((he₂.prod_bot (P := P) 0).eventually_injOn hfin).and
      ((hd₁.prod_bot (P := P) 0).eventually_injOn hfin))
  have hN := he₂.prod_bot (P := P) j₀
  have hN' := hd₁.prod_bot (P := P) j₀
  have hle : ∀ j, d₁ j ⊓ d₂ j ≤ d₁ j := fun j => inf_le_left
  have hle' : ∀ j, d₁ (j + j₀) ≤ d₁ (0 + j₀) := fun j => hd₁.2.2.1 (by omega)
  refine ⟨G × P, inferInstance, S, fun j => (d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod ⊥,
    fun j => (d₁ (j + j₀)).prod ⊥,
    1 / 2 + (b + Fintype.card D.index) / Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2),
    hasPropertyT_prod hT, closure_cayleyGeneratingSet D Λ p hι hΛgen hp.pos,
    inv_mem_cayleyGeneratingSet D Λ p hι hΛinv, one_notMem_cayleyGeneratingSet D Λ p hι hΛ1, hSne,
    hN, hN', fun j => Subgroup.prod_mono ((hle _).trans (hle' j)) le_rfl, fun j => ?_,
    fun j => ?_, fun j => (hj₀ (j + j₀) (by omega)).1, fun j => (hj₀ (j + j₀) (by omega)).2,
    fun r => (hN.eventually_injOn (wordBall_finite S r)).and
      (hN'.eventually_injOn (wordBall_finite S r)), ?_, fun j => ?_⟩
  · have := he₂.2.1 (j + j₀)
    rw [relIndex_prod_bot ((hle _).trans (hle' j))]
    exact exists_relIndex_of_le hp ((hle _).trans (hle' j)) (hi₂' _)
  · have := hd₁.2.1 (j + j₀)
    rw [relIndex_prod_bot (hle' j)]
    exact exists_relIndex_of_le hp (hle' j) (hi₁ _)
  · have h1 : ∀ j, normalizedAdjacencyRank (ZMod p) ((d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod ⊥) S =
        1 / 2 + ((b - normalizedNullity M (c₁.term (j + j₀) ⊓ c₂.term (j + j₀))) +
          Fintype.card D.index) / Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) := by
      intro j
      have := hd₁.1 (j + j₀)
      have := hd₂.1 (j + j₀)
      rw [hrank _ inferInstance (hi₂' _), hnrk₂]
    rw [funext h1]
    have := (((hν.comp (tendsto_add_atTop_nat j₀)).const_sub (b : ℝ)).add_const
      (Fintype.card D.index : ℝ)).div_const
      (Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) : ℝ) |>.const_add (1 / 2 : ℝ)
    simpa [Function.comp_def] using this
  · have := hd₁.1 (j + j₀)
    show normalizedAdjacencyRank (ZMod p) ((d₁ (j + j₀)).prod ⊥) S ≤ _
    rw [hrank _ inferInstance (hi₁ _), hnrk₁]
    have hS : (Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) : ℝ) ≤ S.card := by
      exact_mod_cast card_le_card_cayleyGeneratingSet D Λ p hι hp.pos
    have h1 := terms (j + j₀)
    have h2 : 1 / (S.card : ℝ) ≤
        1 / (Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) : ℝ) :=
      one_div_le_one_div_of_le hcard hS
    have h3 : (b - normalizedNullity M (c₁.term (j + j₀)) + Fintype.card D.index) /
        (Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) : ℝ) ≤
        (b + Fintype.card D.index) /
          (Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) : ℝ) -
          1 / (Fintype.card (Coordinate (Fin a) (Fin b) D.index → ZMod 2) : ℝ) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hcard.le
    linarith

end B0080
