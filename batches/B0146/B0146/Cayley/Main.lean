module

public import B0080.Cayley.Main
public import B0146.Cayley.Generators
public import B0146.Cayley.Rank
public import B0146.Statements.Main

@[expose] public section

namespace B0146

open Filter Topology MonoidAlgebra Lueck

open B0080 (HasPropertyT normalizedRank normalizedAdjacencyRank IsResidualChain wordBall)

noncomputable section

theorem normalizedAdjacencyRank_cayleyGeneratingSet {G : Type*} [Group G] {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod 2) G)) (T : Finset G) (H : Subgroup G)
    [H.Normal] [H.FiniteIndex] :
    normalizedAdjacencyRank (ZMod 2)
      (H.prod (⊥ : Subgroup (TensorHeisenbergGroup (Fin a ⊕ Unit) (Fin b ⊕ Unit))))
      (cayleyGeneratingSet (Matrix.fromBlocks A 0 0 1) T) =
      (2 * normalizedRank A H + 4) /
        Fintype.card (TensorHeisenbergGroup (Fin a ⊕ Unit) (Fin b ⊕ Unit)) := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  set P := TensorHeisenbergGroup (Fin a ⊕ Unit) (Fin b ⊕ Unit)
  have hsurj : Function.Surjective ((QuotientGroup.mk' H).prodMap (MonoidHom.id P)) := by
    rintro ⟨q, π⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    exact ⟨(g, π), rfl⟩
  have hker : ((QuotientGroup.mk' H).prodMap (MonoidHom.id P)).ker = H.prod ⊥ := by
    rw [MonoidHom.ker_prodMap, QuotientGroup.ker_mk', MonoidHom.ker_id]
  have hA := B0080.normalizedRank_ker (k := ZMod 2) (QuotientGroup.mk' H)
    (QuotientGroup.mk'_surjective H) A
  rw [QuotientGroup.ker_mk'] at hA
  have hC : (Matrix.fromBlocks A 0 0 1 : Matrix (Fin a ⊕ Unit) (Fin b ⊕ Unit) _).map
      (mapDomain (QuotientGroup.mk' H)) =
      Matrix.fromBlocks (A.map (mapDomain (QuotientGroup.mk' H))) 0 0 1 := by
    rw [Matrix.fromBlocks_map, Matrix.map_zero _ (mapDomain_zero _),
      Matrix.map_zero _ (mapDomain_zero _), Matrix.map_one _ (mapDomain_zero _) (mapDomain_one _)]
  rw [← hker, B0080.normalizedAdjacencyRank_ker _ hsurj, sum_cayleyGeneratingSet,
    rank_regularMatrix_cayleyElement _ T (QuotientGroup.mk' H) (Sum.inr ()) (Sum.inr ())
      (by simp [Matrix.fromBlocks_apply₂₂]),
    hC, B0080.rank_regularMatrix_fromBlocks_zero_zero, B0080.rank_regularMatrix_one,
    Fintype.card_unit, one_mul, hA, Fintype.card_prod]
  have hq : (0 : ℝ) < Fintype.card (G ⧸ H) := Nat.cast_pos.mpr Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  push_cast
  field_simp
  ring

theorem cayley_rank_dependence_two : Statements.CayleyRankDependenceTwo := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have : CharP (ZMod 2) (Setting.ofPrime 2).p := ZMod.charP 2
  obtain ⟨r, a, b, M, ⟨c₁, L₁, h₁, p₁, -, terms⟩, ⟨c₂, h₂, p₂⟩, -⟩ :=
    (Setting.ofPrime 2).exists_counterexample (ZMod 2)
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
  obtain ⟨G, _, ι, hfg, hT, hι, hchain⟩ :=
    B0080.exists_kazhdan_embedding 2 (FreeGroup (Fin (r + 1)))
  obtain ⟨d₁, hd₁, hi₁, hc₁, -⟩ := hchain c₁.term (B0080.isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂, -⟩ := hchain c₂.term (B0080.isResidualChain_term c₂) p₂
  have hτ : Function.Injective fun m : ℕ => ι (FreeGroup.of 0 ^ (m + 1)) := fun m m' h => by
    have h' := congrArg B0080.exponentSum (hι h)
    simp only [B0080.exponentSum_pow, Nat.cast_add, Nat.cast_one] at h'
    omega
  have : Infinite G := Infinite.of_injective _ hτ
  set A := M.map fun x => x.mapDomain ι
  set C : Matrix (Fin a ⊕ Unit) (Fin b ⊕ Unit) (MonoidAlgebra (ZMod 2) G) :=
    Matrix.fromBlocks A 0 0 1
  obtain ⟨T, hTgen, hTinv, hT1, hTne, hTE⟩ := exists_symmetric_generators_avoiding (entrySupport C)
  set P := TensorHeisenbergGroup (Fin a ⊕ Unit) (Fin b ⊕ Unit)
  set S := cayleyGeneratingSet C T
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hrank : ∀ H : Subgroup G, H.Normal → H.FiniteIndex →
      normalizedAdjacencyRank (ZMod 2) (H.prod (⊥ : Subgroup P)) S =
        (2 * normalizedRank A H + 4) / Fintype.card P := fun H _ _ =>
    normalizedAdjacencyRank_cayleyGeneratingSet A T H
  have hnrk₁ := B0080.normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁
  have hnrk₂ : ∀ j, normalizedRank A (d₁ j ⊓ d₂ j) =
      b - normalizedNullity M (c₁.term j ⊓ c₂.term j) := by
    intro j
    have := hd₁.1 j
    have := hd₂.1 j
    have := hd₁.2.1 j
    have := hd₂.2.1 j
    rw [B0080.normalizedRank_map, Subgroup.comap_inf, hc₁, hc₂, B0080.normalizedRank_eq_sub,
      Fintype.card_fin]
  have hν : Tendsto (fun j => normalizedNullity M (c₁.term j ⊓ c₂.term j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun j => normalizedNullity_nonneg _ _) fun j => ?_
    exact Lueck.normalizedNullity_le M inf_le_right
      (B0080.exists_relIndex_of_le hp inf_le_right (B0080.exists_index_inf hp (p₁ j) (p₂ j)))
  have he₂ : IsResidualChain fun j => d₁ j ⊓ d₂ j := hd₁.inf hd₂
  have hi₂' : ∀ j, ∃ e, (d₁ j ⊓ d₂ j).index = 2 ^ e := fun j => by
    have := hd₁.1 j
    exact B0080.exists_index_inf hp (hi₁ j) (hi₂ j)
  have hSne : S.Nonempty := Finset.card_pos.mp <|
    Fintype.card_pos.trans_le (card_le_card_cayleyGeneratingSet C T hTE hTne)
  have hfin : (insert 1 (S : Set (G × P))).Finite := S.finite_toSet.insert 1
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (((he₂.prod_bot (P := P) 0).eventually_injOn hfin).and
      ((hd₁.prod_bot (P := P) 0).eventually_injOn hfin))
  have hN := he₂.prod_bot (P := P) j₀
  have hN' := hd₁.prod_bot (P := P) j₀
  have hindex : ∀ D : Subgroup G, (∃ e, D.index = 2 ^ e) →
      ∃ e, (D.prod (⊥ : Subgroup P)).index = 2 ^ e := by
    rintro D ⟨e, he⟩
    exact ⟨e + (Fintype.card (Fin a ⊕ Unit) + Fintype.card (Fin b ⊕ Unit) +
      Fintype.card (Fin a ⊕ Unit) * Fintype.card (Fin b ⊕ Unit)), by
        rw [Subgroup.index_prod, Subgroup.index_bot, TensorHeisenbergGroup.natCard_eq, he,
          ← pow_add]⟩
  refine ⟨G × P, inferInstance, S, fun j => (d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod ⊥,
    fun j => (d₁ (j + j₀)).prod ⊥, (2 * b + 4) / Fintype.card P,
    (2 * (b - L₁) + 4) / Fintype.card P, B0080.hasPropertyT_prod hT,
    closure_cayleyGeneratingSet C T hTgen hTE hTne, inv_mem_cayleyGeneratingSet C T hTinv,
    one_notMem_cayleyGeneratingSet C T hT1, hSne, hN, hN',
    fun j => Subgroup.prod_mono inf_le_left le_rfl,
    fun j => hindex _ (hi₂' _), fun j => hindex _ (hi₁ _),
    fun j => (hj₀ (j + j₀) (by omega)).1, fun j => (hj₀ (j + j₀) (by omega)).2,
    fun r => (hN.eventually_injOn (B0080.wordBall_finite S r)).and
      (hN'.eventually_injOn (B0080.wordBall_finite S r)), ?_, ?_, fun j => ?_⟩
  · have h1 : ∀ j, normalizedAdjacencyRank (ZMod 2) ((d₁ (j + j₀) ⊓ d₂ (j + j₀)).prod ⊥) S =
        (2 * (b - normalizedNullity M (c₁.term (j + j₀) ⊓ c₂.term (j + j₀))) + 4) /
          Fintype.card P := by
      intro j
      have := he₂.1 (j + j₀)
      have := he₂.2.1 (j + j₀)
      rw [hrank _ inferInstance inferInstance, hnrk₂]
    rw [funext h1]
    have := ((((hν.comp (tendsto_add_atTop_nat j₀)).const_sub (b : ℝ)).const_mul 2).add_const
      (4 : ℝ)).div_const (Fintype.card P : ℝ)
    simpa [Function.comp_def] using this
  · have h1 : ∀ j, normalizedAdjacencyRank (ZMod 2) ((d₁ (j + j₀)).prod ⊥) S =
        (2 * (b - normalizedNullity M (c₁.term (j + j₀))) + 4) / Fintype.card P := by
      intro j
      have := hd₁.1 (j + j₀)
      have := hd₁.2.1 (j + j₀)
      rw [hrank _ inferInstance inferInstance, hnrk₁]
    rw [funext h1]
    exact ((((h₁.comp (tendsto_add_atTop_nat j₀)).const_sub (b : ℝ)).const_mul 2).add_const
      (4 : ℝ)).div_const (Fintype.card P : ℝ)
  · have := hd₁.1 (j + j₀)
    have := hd₁.2.1 (j + j₀)
    show normalizedAdjacencyRank (ZMod 2) ((d₁ (j + j₀)).prod ⊥) S ≤ _
    rw [hrank _ inferInstance inferInstance, hnrk₁]
    have hS : (Fintype.card P : ℝ) ≤ S.card := by
      exact_mod_cast card_le_card_cayleyGeneratingSet C T hTE hTne
    have h1 := terms (j + j₀)
    have h2 : 2 / (S.card : ℝ) ≤ 2 / (Fintype.card P : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hcard hS
    have h3 : (2 * (b - normalizedNullity M (c₁.term (j + j₀))) + 4) / (Fintype.card P : ℝ) ≤
        (2 * b + 4) / (Fintype.card P : ℝ) - 2 / (Fintype.card P : ℝ) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hcard.le
    linarith

theorem cayley_rank_dependence_every_prime (p : ℕ) [Fact p.Prime] :
    ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ) (N N' : ℕ → Subgroup Γ) (L : ℝ),
      HasPropertyT Γ ∧ Subgroup.closure (S : Set Γ) = ⊤ ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ (1 : Γ) ∉ S ∧
      S.Nonempty ∧ IsResidualChain N ∧ IsResidualChain N' ∧ (∀ j, N j ≤ N' 0) ∧
      (∀ j, ∃ e, (N j).relIndex (N' 0) = p ^ e) ∧ (∀ j, ∃ e, (N' j).relIndex (N' 0) = p ^ e) ∧
      (∀ j, Set.InjOn (fun g : Γ => (g : Γ ⧸ N j)) (insert 1 (S : Set Γ))) ∧
      (∀ j, Set.InjOn (fun g : Γ => (g : Γ ⧸ N' j)) (insert 1 (S : Set Γ))) ∧
      (∀ r, ∀ᶠ j in atTop, Set.InjOn (fun g : Γ => (g : Γ ⧸ N j)) (wordBall S r) ∧
        Set.InjOn (fun g : Γ => (g : Γ ⧸ N' j)) (wordBall S r)) ∧
      Tendsto (fun j => normalizedAdjacencyRank (ZMod p) (N j) S) atTop (𝓝 L) ∧
      ∀ j, normalizedAdjacencyRank (ZMod p) (N' j) S ≤ L - 1 / (S.card : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨Γ, _, S, N, N', L, -, hT, hgen, hinv, h1, hne, hN, hN', hle, hiN, hiN', inj, inj',
      balls, lim, -, bound⟩ := cayley_rank_dependence_two
    have hle0 : ∀ j, N j ≤ N' 0 := fun j => (hle j).trans (hN'.2.2.1 (Nat.zero_le j))
    refine ⟨Γ, inferInstance, S, N, N', L, hT, hgen, hinv, h1, hne, hN, hN', hle0,
      fun j => B0080.exists_relIndex_of_le Nat.prime_two (hle0 j) (hiN j),
      fun j => B0080.exists_relIndex_of_le Nat.prime_two (hN'.2.2.1 (Nat.zero_le j)) (hiN' j),
      inj, inj', balls, lim, fun j => ?_⟩
    have hS : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have h12 : 1 / (S.card : ℝ) ≤ 2 / S.card := div_le_div_of_nonneg_right (by norm_num) hS.le
    linarith [bound j]
  · exact B0080.cayley_rank_dependence p hp2

end

end B0146
