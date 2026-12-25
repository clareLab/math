module

public import B0117.CocycleReduction
public import B0117.TwoBlockRank
public import Mathlib.FieldTheory.Perfect
public import B0117.Statements.Main

@[expose] public section

namespace B0117

open B0055

open Finset Function Statements B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

omit [Field K] [AddCommGroup V] [Module K V] in
theorem invariant_of_swap {a b : Fin d} (hab : a ≠ b) {f : (Fin d → V) → K}
    (hH : ∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, f (h ∘ u) = f h)
    (hτ : ∀ h, f (h ∘ Equiv.swap a b) = f h) (π : Equiv.Perm (Fin d)) (h : Fin d → V) :
    f (h ∘ π) = f h := by
  have hswap : ∀ i, ∀ h, f (h ∘ Equiv.swap i a) = f h := by
    intro i h
    by_cases hia : i = a
    · rw [hia, Equiv.swap_self]; rfl
    by_cases hib : i = b
    · rw [hib, Equiv.swap_comm]; exact hτ h
    have e : Equiv.swap i a = Equiv.swap b i * Equiv.swap a b * Equiv.swap b i :=
      (Equiv.swap_mul_swap_mul_swap hab (Ne.symm hia)).symm
    have hfix : (Equiv.swap b i) a = a :=
      Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hia)
    rw [e, comp_perm_mul, hH _ hfix, comp_perm_mul, hτ, hH _ hfix]
  have hπ : (Equiv.swap (π a) a * π) a = a := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have e : π = Equiv.swap (π a) a * (Equiv.swap (π a) a * π) := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [e, comp_perm_mul, hH _ hπ, hswap]

theorem partitionRankLE_congr {T T' : (Fin d → V) → K} {r : ℕ} (hT : PartitionRankLE T r)
    (h : ∀ x, T x = T' x) : PartitionRankLE T' r := by
  have : T = T' := funext h
  exact this ▸ hT

theorem partitionRankLE_mono (hd : 2 ≤ d) {T : (Fin d → V) → K} {r r' : ℕ}
    (hT : PartitionRankLE T r) (hr : r ≤ r') : PartitionRankLE T r' :=
  partitionRankLE_of_decompOn hd ((decompOn_of_partitionRankLE hT Set.univ).mono hr)

theorem isMultilinearOn_map_embedding {s : ℕ} (e : Fin s ↪ Fin d) {C : Finset (Fin s)}
    {f : (Fin s → V) → K} (hf : IsMultilinearOn C f) :
    IsMultilinearOn (C.map e) (fun h => f (h ∘ e)) where
  eq_of_eqOn h h' hh := hf.eq_of_eqOn _ _ fun j hj => hh (e j) (mem_map_of_mem e hj)
  map_add h i hi x y := by
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    simp only [update_comp_eq_of_injective _ e.injective]
    exact hf.map_add _ j hj x y
  map_smul h i hi c x := by
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    simp only [update_comp_eq_of_injective _ e.injective]
    exact hf.map_smul _ j hj c x

theorem map_orderEmbOfFin_univ {s : ℕ} {J : Finset (Fin d)} (hJ : J.card = s) :
    (univ : Finset (Fin s)).map (J.orderEmbOfFin hJ).toEmbedding = J := by
  ext x
  rw [mem_map, mem_iff_orderEmbOfFin hJ]
  simp

theorem expansion_twoBlockSum {m : ℕ} (σ : (Fin (m + 1) → V) →ₘₗ[K] K) {s : ℕ}
    (hs : PartitionRankLE (⇑σ) s) (i j : Fin (2 * m + 2)) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Term K V (2 * m + 2)),
      Fintype.card ι ≤ 2 ^ (2 * m + 2) * s ∧
      IsExpansion Set.univ (twoBlockSum σ i j) (2 * (2 * m + 3) ^ (m + 1) - 1) t := by
  obtain ⟨A, fa, fb, hA, hσ⟩ := hs
  let S := (univ : Finset (Fin (2 * m + 2))).powersetCard (m + 1) |>.filter
    fun J => i ∈ J ∧ j ∉ J
  have hS : ∀ J ∈ S, J.card = m + 1 := fun J hJ => (mem_powersetCard.1 (mem_filter.1 hJ).1).2
  let emb : S → (Fin (m + 1) ↪ Fin (2 * m + 2)) := fun J =>
    (J.1.orderEmbOfFin (hS J.1 J.2)).toEmbedding
  let r : S × Fin s → Term K V (2 * m + 2) := fun p =>
    ⟨{(A p.2).map (emb p.1), (A p.2)ᶜ.map (emb p.1)}, fun B =>
      if B = (A p.2).map (emb p.1) then fun h => fa p.2 (fun x => (h ∘ emb p.1) x)
      else fun h => fb p.2 (fun x => (h ∘ emb p.1) x), 1⟩
  have hne : ∀ p : S × Fin s, (A p.2).map (emb p.1) ≠ (A p.2)ᶜ.map (emb p.1) := by
    intro p h
    have := Finset.map_injective _ h
    exact ne_compl_of_nonempty (hA p.2).1 this
  have hrv : ∀ p : S × Fin s, (r p).IsValid p.1.1 ∧ 2 ≤ (r p).P.card := by
    intro p
    refine ⟨⟨isPartition_pair_of ((hA p.2).1.map) ((hA p.2).2.map)
      (Finset.disjoint_map _ |>.2 disjoint_compl_right) ?_, fun B hB => ?_⟩, ?_⟩
    · rw [← map_union, union_compl]
      exact map_orderEmbOfFin_univ _
    · rcases mem_insert.1 hB with rfl | hB
      · simp only [r, ↓reduceIte]
        exact isMultilinearOn_map_embedding (emb p.1)
          (IsMultilinearOn.of_multilinearMap (A p.2) (fa p.2))
      · rw [mem_singleton.1 hB]
        simp only [r, (hne p).symm, ↓reduceIte]
        exact isMultilinearOn_map_embedding (emb p.1)
          (IsMultilinearOn.of_multilinearMap (A p.2)ᶜ (fb p.2))
    · show 2 ≤ ({(A p.2).map (emb p.1), (A p.2)ᶜ.map (emb p.1)} :
        Finset (Finset (Fin (2 * m + 2)))).card
      rw [card_pair (hne p)]
  have hJmem : ∀ J : S, J.1 ∈ (twoBlockTerm σ J.1).P := fun J => mem_insert_self _ _
  let t : S × Fin s → Term K V (2 * m + 2) := fun p => (twoBlockTerm σ p.1.1).replace p.1.1 (r p)
  have hreval : ∀ (p : S × Fin s) h, (r p).eval h =
      fa p.2 (fun x => (h ∘ emb p.1) x) * fb p.2 (fun x => (h ∘ emb p.1) x) := by
    intro p h
    simp only [Term.eval, r, one_mul]
    rw [prod_pair (hne p)]
    simp only [↓reduceIte, (hne p).symm]
  refine ⟨S × Fin s, inferInstance, t, ?_, ⟨fun p => ⟨?_, ?_, ?_⟩, fun h _ => ?_⟩⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    refine Nat.mul_le_mul_right _ ((card_le_univ _).trans ?_)
    rw [Fintype.card_finset, Fintype.card_fin]
  · exact (twoBlockTerm_isValid σ (hS _ p.1.2)).1.replace (hJmem p.1) (hrv p).1
  · exact Term.card_replace_ge (twoBlockTerm_isValid σ (hS _ p.1.2)).1 (hJmem p.1) (hrv p).1
      (hrv p).2
  · have := Term.weight_replace_lt (twoBlockTerm_isValid σ (hS _ p.1.2)).1 (hJmem p.1)
      (hrv p).1 (hrv p).2
    rw [twoBlockTerm_weight σ (hS _ p.1.2)] at this
    show weight ((twoBlockTerm σ p.1.1).replace p.1.1 (r p)).P ≤ 2 * (2 * m + 3) ^ (m + 1) - 1
    omega
  · unfold twoBlockSum
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hJc := hS J.1 J.2
    have hJne : J.1 ≠ J.1ᶜ := ne_compl_of_nonempty (card_pos.1 (by omega))
    have he : ∀ l, (t (J, l)).eval h = blockVal σ J.1ᶜ h *
        (fa l (fun x => (h ∘ emb J) x) * fb l (fun x => (h ∘ emb J) x)) := by
      intro l
      simp only [t]
      rw [Term.eval_replace_eq (twoBlockTerm_isValid σ hJc).1 (hJmem J) (hrv (J, l)).1,
        hreval]
      simp only [twoBlockTerm, one_mul]
      rw [show ({J.1, J.1ᶜ} : Finset (Finset (Fin (2 * m + 2)))).erase J.1 = {J.1ᶜ} by
        rw [erase_insert (by simp)]]
      simp only [prod_singleton]
      rfl
    simp only [he]
    rw [← Finset.mul_sum, mul_comm]
    congr 1
    unfold blockVal
    rw [dite_eq_left hJc]
    rw [hσ]
    rfl

theorem sum_mul_sum_eq_lt {ν : Type} [Fintype ν] [LinearOrder ν] (u v : ν → K) :
    (∑ i, u i) * (∑ i, v i) = ∑ i, u i * v i +
      ∑ p ∈ univ.filter (fun p : ν × ν => p.1 < p.2), u p.1 * v p.2 +
      ∑ p ∈ univ.filter (fun p : ν × ν => p.1 < p.2), v p.1 * u p.2 := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_filter_add_sum_filter_not (univ ×ˢ univ) (fun p : ν × ν => p.1 = p.2)]
  have h1 : ∑ p ∈ (univ ×ˢ univ).filter (fun p : ν × ν => p.1 = p.2), u p.1 * v p.2 =
      ∑ i, u i * v i := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h2 : (univ ×ˢ univ).filter (fun p : ν × ν => ¬p.1 = p.2) =
      univ.filter (fun p : ν × ν => p.1 < p.2) ∪ univ.filter (fun p : ν × ν => p.2 < p.1) := by
    ext p
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_union]
    constructor
    · intro hp; rcases lt_or_gt_of_ne hp with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
  have h3 : Disjoint (univ.filter (fun p : ν × ν => p.1 < p.2))
      (univ.filter (fun p : ν × ν => p.2 < p.1)) := by
    rw [disjoint_filter]
    intro p _ h h'
    exact lt_asymm h h'
  have h4 : ∑ p ∈ univ.filter (fun p : ν × ν => p.2 < p.1), u p.1 * v p.2 =
      ∑ p ∈ univ.filter (fun p : ν × ν => p.1 < p.2), v p.1 * u p.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun p _ => Prod.swap_swap p)
      (fun p _ => Prod.swap_swap p) (fun p _ => by simp [mul_comm])
    · intro p hp; simpa using hp
    · intro p hp; simpa using hp
  rw [h1, h2, sum_union h3, h4]
  ring

theorem blockVal_sum_smul {s : ℕ} {ν : Type} [Fintype ν] (c : ν → K)
    (w : ν → (Fin s → V) →ₘₗ[K] K) (J : Finset (Fin d)) (h : Fin d → V) :
    blockVal (∑ i, c i • w i) J h = ∑ i, c i * blockVal (w i) J h := by
  unfold blockVal
  split_ifs
  · simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  · simp

noncomputable def mixedTwoBlockSum {m : ℕ} (w w' : (Fin (m + 1) → V) →ₘₗ[K] K)
    (i : Fin (2 * m + 2)) (h : Fin (2 * m + 2) → V) : K :=
  ∑ J ∈ (univ.powersetCard (m + 1)).filter (fun J => i ∈ J), blockVal w J h * blockVal w' Jᶜ h

theorem mixedTwoBlockSum_comp_perm {m : ℕ} {w w' : (Fin (m + 1) → V) →ₘₗ[K] K}
    (hw : ∀ (π : Equiv.Perm (Fin (m + 1))) h, w (h ∘ π) = w h)
    (hw' : ∀ (π : Equiv.Perm (Fin (m + 1))) h, w' (h ∘ π) = w' h) (i : Fin (2 * m + 2))
    (π : Equiv.Perm (Fin (2 * m + 2))) (h : Fin (2 * m + 2) → V) :
    mixedTwoBlockSum w w' i (h ∘ π) = mixedTwoBlockSum w w' (π i) h := by
  have hs : IsSymmetricOn univ (⇑w) := fun τ _ h => hw τ h
  have hs' : IsSymmetricOn univ (⇑w') := fun τ _ h => hw' τ h
  unfold mixedTwoBlockSum
  refine Finset.sum_nbij' (fun J => J.map π.toEmbedding) (fun J => J.map π.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map, mem_map_equiv,
      Equiv.symm_apply_apply] at hJ ⊢
    exact hJ
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map, mem_map_equiv,
      Equiv.symm_symm] at hJ ⊢
    exact hJ
  · intro J _
    exact Term.map_map_symm J π
  · intro J _
    have := Term.map_map_symm J π.symm
    rwa [Equiv.symm_symm] at this
  · intro J _
    rw [← map_compl_perm, blockVal_eq_blockEval, blockVal_eq_blockEval, blockVal_eq_blockEval,
      blockVal_eq_blockEval, blockEval_map_perm hs, blockEval_map_perm hs']

theorem mixedTwoBlockSum_sub [CharP K 2] {m : ℕ} (w w' : (Fin (m + 1) → V) →ₘₗ[K] K)
    (a b : Fin (2 * m + 2)) (h : Fin (2 * m + 2) → V) :
    mixedTwoBlockSum w w' a h - mixedTwoBlockSum w w' b h =
      ∑ J ∈ (univ.powersetCard (m + 1)).filter (fun J => a ∈ J ∧ b ∉ J),
        (blockVal w J h * blockVal w' Jᶜ h + blockVal w' J h * blockVal w Jᶜ h) := by
  have hc : ∑ J ∈ (univ : Finset (Fin (2 * m + 2))).powersetCard (m + 1),
      (if a ∈ J ∧ b ∉ J then blockVal w' J h * blockVal w Jᶜ h else 0) =
      ∑ J ∈ (univ : Finset (Fin (2 * m + 2))).powersetCard (m + 1),
      (if b ∈ J ∧ a ∉ J then blockVal w J h * blockVal w' Jᶜ h else 0) := by
    refine Finset.sum_nbij' (fun J => Jᶜ) (fun J => Jᶜ) ?_ ?_ (fun J _ => compl_compl J)
      (fun J _ => compl_compl J) (fun J _ => ?_)
    · intro J hJ
      simp only [mem_powersetCard, subset_univ, true_and] at hJ ⊢
      exact card_compl_half hJ
    · intro J hJ
      simp only [mem_powersetCard, subset_univ, true_and] at hJ ⊢
      exact card_compl_half hJ
    · by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;> simp [ha, hb, mul_comm]
  unfold mixedTwoBlockSum
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_filter]
  rw [hc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;> simp [ha, hb, CharTwo.neg_eq]

theorem mixedTwoBlockSum_isMultilinearOn {m : ℕ} (w w' : (Fin (m + 1) → V) →ₘₗ[K] K)
    (i : Fin (2 * m + 2)) : IsMultilinearOn univ (mixedTwoBlockSum w w' i) ∧
      DecompOn Set.univ univ (mixedTwoBlockSum w w' i) (2 ^ (2 * m + 2)) := by
  let S := (univ : Finset (Fin (2 * m + 2))).powersetCard (m + 1) |>.filter
    fun J => i ∈ J
  have hJ : ∀ J ∈ S, J.Nonempty ∧ Jᶜ.Nonempty := by
    intro J hJ'
    have hc : J.card = m + 1 := (mem_powersetCard.1 (mem_filter.1 hJ').1).2
    exact ⟨card_pos.1 (by omega), card_pos.1 (by rw [card_compl_half hc]; omega)⟩
  have hterm : ∀ J ∈ S, IsMultilinearOn univ (fun h => blockVal w J h * blockVal w' Jᶜ h) ∧
      DecompOn Set.univ univ (fun h => blockVal w J h * blockVal w' Jᶜ h) 1 := by
    intro J hJ'
    have hu : J ∪ Jᶜ = univ := union_compl J
    have h1 := blockEval_isMultilinearOn (isMultilinearOn_univ w) J
    have h2 := blockEval_isMultilinearOn (isMultilinearOn_univ w') Jᶜ
    refine ⟨?_, decompOn_mul (hJ J hJ').1 (hJ J hJ').2 disjoint_compl_right hu h1 h2⟩
    have := IsMultilinearOn.mul_of_disjoint (hJ J hJ').1 (hJ J hJ').2 disjoint_compl_right h1 h2
    rwa [hu] at this
  refine ⟨(IsMultilinearOn.sum S fun J hJ' => (hterm J hJ').1).congr fun h => rfl, ?_⟩
  refine ((DecompOn.sum S fun J hJ' => (hterm J hJ').2).congr fun h _ => rfl).mono ?_
  rw [mul_one]
  calc S.card ≤ (univ : Finset (Finset (Fin (2 * m + 2)))).card := card_le_univ S
    _ = 2 ^ (2 * m + 2) := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]

theorem twoBlockSum_sum_smul {m : ℕ} {ν : Type} [Fintype ν] [LinearOrder ν] [CharP K 2]
    (c : ν → K) (w : ν → (Fin (m + 1) → V) →ₘₗ[K] K) (a b : Fin (2 * m + 2))
    (h : Fin (2 * m + 2) → V) :
    twoBlockSum (∑ i, c i • w i) a b h = ∑ i, c i ^ 2 * twoBlockSum (w i) a b h +
      ∑ p ∈ univ.filter (fun p : ν × ν => p.1 < p.2), c p.1 * c p.2 *
        (mixedTwoBlockSum (w p.1) (w p.2) a h - mixedTwoBlockSum (w p.1) (w p.2) b h) := by
  have e1 : ∀ J : Finset (Fin (2 * m + 2)),
      (∑ i, c i * blockVal (w i) J h) * (∑ i, c i * blockVal (w i) Jᶜ h) =
      ∑ i, c i ^ 2 * (blockVal (w i) J h * blockVal (w i) Jᶜ h) +
      ∑ p ∈ univ.filter (fun p : ν × ν => p.1 < p.2), c p.1 * c p.2 *
        (blockVal (w p.1) J h * blockVal (w p.2) Jᶜ h +
          blockVal (w p.2) J h * blockVal (w p.1) Jᶜ h) := by
    intro J
    rw [sum_mul_sum_eq_lt, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∑ i, c i ^ 2 * twoBlockSum (w i) a b h =
      ∑ J ∈ (univ.powersetCard (m + 1)).filter (fun J => a ∈ J ∧ b ∉ J),
        ∑ i, c i ^ 2 * (blockVal (w i) J h * blockVal (w i) Jᶜ h) := by
    simp only [twoBlockSum, Finset.mul_sum]
    exact Finset.sum_comm
  have e3 : ∑ p ∈ univ.filter (fun p : ν × ν => p.1 < p.2), c p.1 * c p.2 *
      (mixedTwoBlockSum (w p.1) (w p.2) a h - mixedTwoBlockSum (w p.1) (w p.2) b h) =
      ∑ J ∈ (univ.powersetCard (m + 1)).filter (fun J => a ∈ J ∧ b ∉ J),
        ∑ p ∈ univ.filter (fun p : ν × ν => p.1 < p.2), c p.1 * c p.2 *
          (blockVal (w p.1) J h * blockVal (w p.2) Jᶜ h +
            blockVal (w p.2) J h * blockVal (w p.1) Jᶜ h) := by
    simp only [mixedTwoBlockSum_sub, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e2, e3, ← Finset.sum_add_distrib]
  unfold twoBlockSum
  exact Finset.sum_congr rfl fun J _ => by rw [blockVal_sum_smul, blockVal_sum_smul, e1]

theorem twoBlockObstruction : Statements.TwoBlockObstruction := by
  intro m hm
  have hab : lastPos m ≠ penultPos m := (penultPos_ne_lastPos m).symm
  have hac : lastPos m ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h
    simp [lastPos] at this
  have hbc : penultPos m ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h
    simp only [penultPos, Fin.val_mk] at this
    omega
  have hswap : Equiv.swap (penultPos m) (lastPos m) = Equiv.swap (lastPos m) (penultPos m) :=
    Equiv.swap_comm _ _
  have hd : 2 ≤ 2 * m + 2 := by omega
  obtain ⟨C₁, h₁⟩ := cocycle_reduction hab hac hbc ((2 * m + 2) * (2 * m + 2 + 1) ^ (2 * m + 2))
  obtain ⟨C₂, h₂⟩ := cocycle_reduction hab hac hbc (2 * (2 * m + 3) ^ (m + 1) - 1)
  obtain ⟨C₃, h₃⟩ := partitionRankLE_of_twoBlock m hm
  set N := 2 ^ (2 * m + 2) with hN
  set M₁ := C₁ * C₁ + C₁ + C₁ with hM₁
  set Ci := C₁ + (M₁ * N + M₁ + N) with hCi
  set N' := N * 1 + N + 1 with hN'
  set Cs := C₂ * (1 + N') ^ C₂ + N' * C₂ + 1 with hCs
  refine ⟨Ci + Cs + C₃, fun K V _ _ _ _ α r hα hr => ?_⟩
  have h2 : (2 : K) = 0 := by
    have := CharTwo.add_self_eq_zero (1 : K)
    linear_combination this
  have hαm := isMultilinearOn_univ α
  refine ⟨?_, fun hK => ?_, fun σ β bb hσ hβ hbb hrel => ⟨fun s hs => ?_, fun S D hS hD => ?_⟩⟩
  · let T : (Fin (2 * m + 2) → V) → K := fun h =>
      α h - α (h ∘ Equiv.swap (lastPos m) (penultPos m))
    have hTm : IsMultilinearOn univ T := by
      refine hαm.sub ?_
      have := hαm.comp_perm (Equiv.swap (lastPos m) (penultPos m))
      rwa [map_univ_perm] at this
    have hT : IsCocycleForm (lastPos m) (penultPos m) ⟨0, by omega⟩ T :=
      isCocycleForm_of_invariant hab hac hbc hα
    have hTr : PartitionRankLE T r := partitionRankLE_congr hr fun h => by
      simp only [T, hswap, CharTwo.sub_eq_add]
    obtain ⟨ι, _, t, hc, ht, hTe⟩ := decompOn_of_partitionRankLE hTr Set.univ
    obtain ⟨B, hBm, hBi, hBd, ν, _, w, e, hν, hw, -, hTeq⟩ :=
      h₁ K V T hTm hT t ⟨fun k => ⟨(ht k).1, (ht k).2, weight_le (ht k).1.part⟩, hTe⟩
    let eν := Fintype.equivFin ν
    have hC₁ : C₁ ≤ Ci + Cs + C₃ :=
      (Nat.le_add_right C₁ _).trans ((Nat.le_add_right Ci Cs).trans (Nat.le_add_right _ C₃))
    have hbound : polyBound C₁ (Fintype.card ι) ≤ (Ci + Cs + C₃) * (1 + r) ^ (Ci + Cs + C₃) :=
      (polyBound_mono (C := C₁) le_rfl hc).trans (polyBound_mono hC₁ le_rfl)
    refine ⟨Fintype.card ν, fun i => e (eν.symm i), fun i => w (eν.symm i),
      hBm.toMultilinearMapUniv, hν.trans hbound, fun i => hw (eν.symm i),
      fun π hπ h => hBi π hπ h, partitionRankLE_of_decompOn hd (hBd.mono hbound), fun h => ?_⟩
    rw [IsMultilinearOn.toMultilinearMapUniv_apply, IsMultilinearOn.toMultilinearMapUniv_apply]
    have hsum : ∑ i, e (eν.symm i) * twoBlock (w (eν.symm i)) h =
        ∑ i, e i * twoBlockSum (w i) (lastPos m) (penultPos m) h := by
      refine Fintype.sum_equiv eν.symm _ _ fun i => ?_
      rw [twoBlock_eq_twoBlockSum, twoBlockSum_comm]
    have hT' : α h - α (h ∘ Equiv.swap (lastPos m) (penultPos m)) =
        B h - B (h ∘ Equiv.swap (lastPos m) (penultPos m)) +
        ∑ i, e i * twoBlockSum (w i) (lastPos m) (penultPos m) h := hTeq h
    rw [hsum, hswap]
    linear_combination hT' + (α (h ∘ Equiv.swap (lastPos m) (penultPos m)) -
      B (h ∘ Equiv.swap (lastPos m) (penultPos m))) * h2
  · let T : (Fin (2 * m + 2) → V) → K := fun h =>
      α h - α (h ∘ Equiv.swap (lastPos m) (penultPos m))
    have hTm : IsMultilinearOn univ T := by
      refine hαm.sub ?_
      have := hαm.comp_perm (Equiv.swap (lastPos m) (penultPos m))
      rwa [map_univ_perm] at this
    have hT : IsCocycleForm (lastPos m) (penultPos m) ⟨0, by omega⟩ T :=
      isCocycleForm_of_invariant hab hac hbc hα
    have hTr : PartitionRankLE T r := partitionRankLE_congr hr fun h => by
      simp only [T, hswap, CharTwo.sub_eq_add]
    obtain ⟨ι, _, t, hc, ht, hTe⟩ := decompOn_of_partitionRankLE hTr Set.univ
    obtain ⟨B, hBm, hBi, hBd, ν, _, w, e, hν, hw, -, hTeq⟩ :=
      h₁ K V T hTm hT t ⟨fun k => ⟨(ht k).1, (ht k).2, weight_le (ht k).1.part⟩, hTe⟩
    obtain ⟨lam, hlam⟩ : ∃ lam : ν → K, ∀ i, lam i ^ 2 = e i :=
      ⟨fun i => (frobeniusEquiv K 2).symm (e i),
        fun i => frobeniusEquiv_symm_pow_p (R := K) (p := 2) (e i)⟩
    let : LinearOrder ν := LinearOrder.lift' (Fintype.equivFin ν) (Fintype.equivFin ν).injective
    obtain ⟨σ, hσdef⟩ : ∃ σ : (Fin (m + 1) → V) →ₘₗ[K] K, σ = ∑ i, lam i • w i := ⟨_, rfl⟩
    have hσs : ∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h := by
      intro π h
      simp only [hσdef, _root_.sum_apply, _root_.smul_apply, hw]
    obtain ⟨F, hF⟩ : ∃ F : Finset (ν × ν), F = univ.filter (fun p : ν × ν => p.1 < p.2) :=
      ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : (Fin (2 * m + 2) → V) → K, ∀ h, Z h =
        ∑ p ∈ F, lam p.1 * lam p.2 * mixedTwoBlockSum (w p.1) (w p.2) (lastPos m) h :=
      ⟨_, fun h => rfl⟩
    have hZm : IsMultilinearOn univ Z := (IsMultilinearOn.sum F fun p _ =>
      (mixedTwoBlockSum_isMultilinearOn (w p.1) (w p.2) (lastPos m)).1.const_mul
        (lam p.1 * lam p.2)).congr fun h => (hZ h).symm
    have hZd : DecompOn Set.univ univ Z (F.card * N) := (DecompOn.sum F fun p _ =>
      (mixedTwoBlockSum_isMultilinearOn (w p.1) (w p.2) (lastPos m)).2.const_mul
        (lam p.1 * lam p.2)).congr fun h _ => (hZ h).symm
    have hZi : ∀ u : Equiv.Perm (Fin (2 * m + 2)), u (lastPos m) = lastPos m →
        ∀ h, Z (h ∘ u) = Z h := by
      intro u hu h
      rw [hZ, hZ]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mixedTwoBlockSum_comp_perm (hw p.1) (hw p.2), hu]
    obtain ⟨βf, hβf⟩ : ∃ βf : (Fin (2 * m + 2) → V) → K, ∀ h, βf h = B h - Z h :=
      ⟨_, fun h => rfl⟩
    have hβm : IsMultilinearOn univ βf := (hBm.sub hZm).congr fun h => (hβf h).symm
    have hβi : ∀ u : Equiv.Perm (Fin (2 * m + 2)), u (lastPos m) = lastPos m →
        ∀ h, βf (h ∘ u) = βf h := by
      intro u hu h
      rw [hβf, hβf, hBi u hu, hZi u hu]
    have hβd : DecompOn Set.univ univ βf (polyBound C₁ (Fintype.card ι) + F.card * N) :=
      (hBd.add (hZd.const_mul (-1))).congr fun h _ => by rw [hβf]; ring
    have hFc : F.card ≤ polyBound M₁ r := by
      have hν' : Fintype.card ν ≤ polyBound C₁ r := hν.trans (polyBound_mono le_rfl hc)
      calc F.card ≤ (univ : Finset (ν × ν)).card := card_le_univ F
        _ = Fintype.card ν * Fintype.card ν := by rw [card_univ, Fintype.card_prod]
        _ ≤ polyBound M₁ r := polyBound_mul hν' hν'
    have hbound : polyBound C₁ (Fintype.card ι) + F.card * N ≤
        (Ci + Cs + C₃) * (1 + r) ^ (Ci + Cs + C₃) := by
      have e1 := polyBound_add (polyBound_mono (C := C₁) le_rfl hc)
        (polyBound_mul hFc (le_polyBound_const N r))
      exact e1.trans (polyBound_mono
        ((Nat.le_add_right Ci Cs).trans (Nat.le_add_right _ C₃)) le_rfl)
    refine ⟨σ, hβm.toMultilinearMapUniv, hσs, fun π hπ h => hβi π hπ h,
      partitionRankLE_of_decompOn hd (hβd.mono hbound), fun h => ?_⟩
    rw [IsMultilinearOn.toMultilinearMapUniv_apply, IsMultilinearOn.toMultilinearMapUniv_apply,
      twoBlock_eq_twoBlockSum, twoBlockSum_comm σ, hswap]
    have hT' : α h + α (h ∘ Equiv.swap (lastPos m) (penultPos m)) =
        B h - B (h ∘ Equiv.swap (lastPos m) (penultPos m)) +
        ∑ i, e i * twoBlockSum (w i) (lastPos m) (penultPos m) h := by
      rw [← hTeq h]
      simp only [T, CharTwo.sub_eq_add]
    have hZs : Z (h ∘ Equiv.swap (lastPos m) (penultPos m)) = ∑ p ∈ F, lam p.1 * lam p.2 *
        mixedTwoBlockSum (w p.1) (w p.2) (penultPos m) h := by
      rw [hZ]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mixedTwoBlockSum_comp_perm (hw p.1) (hw p.2), Equiv.swap_apply_left]
    have hH : twoBlockSum σ (lastPos m) (penultPos m) h =
        ∑ i, e i * twoBlockSum (w i) (lastPos m) (penultPos m) h + Z h -
          Z (h ∘ Equiv.swap (lastPos m) (penultPos m)) := by
      rw [hσdef, twoBlockSum_sum_smul, ← hF, hZs, hZ]
      simp only [hlam, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hβf, hβf]
    linear_combination hT' - hH + (Z (h ∘ Equiv.swap (lastPos m) (penultPos m)) -
      B (h ∘ Equiv.swap (lastPos m) (penultPos m))) * h2
  · obtain ⟨ι, _, t, hcard, hexp⟩ := expansion_twoBlockSum σ hs (lastPos m) (penultPos m)
    obtain ⟨α₀, hα₀⟩ : ∃ α₀ : (Fin (2 * m + 2) → V) → K, ∀ h, α₀ h = α h + β h :=
      ⟨_, fun h => rfl⟩
    have hα₀m : IsMultilinearOn univ α₀ :=
      (hαm.add (isMultilinearOn_univ β)).congr fun h => (hα₀ h).symm
    have hα₀i : ∀ u : Equiv.Perm (Fin (2 * m + 2)), u (lastPos m) = lastPos m →
        ∀ h, α₀ (h ∘ u) = α₀ h := by
      intro u hu h
      rw [hα₀, hα₀, hα u hu, hβ u hu]
    have hT₀m : IsMultilinearOn univ fun h =>
        α₀ h - α₀ (h ∘ Equiv.swap (lastPos m) (penultPos m)) := by
      refine hα₀m.sub ?_
      have := hα₀m.comp_perm (Equiv.swap (lastPos m) (penultPos m))
      rwa [map_univ_perm] at this
    have hT₀ := isCocycleForm_of_invariant hab hac hbc hα₀i
    have hT₀eq : ∀ h, α₀ h - α₀ (h ∘ Equiv.swap (lastPos m) (penultPos m)) =
        twoBlockSum σ (lastPos m) (penultPos m) h := by
      intro h
      have e1 := hrel h
      rw [twoBlock_eq_twoBlockSum, twoBlockSum_comm σ, hswap] at e1
      rw [hα₀, hα₀, CharTwo.sub_eq_add]
      linear_combination e1 + (β h + β (h ∘ Equiv.swap (lastPos m) (penultPos m))) * h2
    have hpos : 0 < 2 * (2 * m + 3) ^ (m + 1) := by positivity
    obtain ⟨B₂, hB₂m, hB₂i, hB₂d, ν₂, _, w₂, e₂, -, -, he₂, hT₂eq⟩ :=
      h₂ K V _ hT₀m hT₀ t ⟨hexp.1, fun h hh => by
        show α₀ h - α₀ (h ∘ Equiv.swap (lastPos m) (penultPos m)) = _
        rw [hT₀eq]
        exact hexp.2 h hh⟩
    have he0 : ∀ i, e₂ i = 0 := he₂ (by omega)
    obtain ⟨S₀, hS₀⟩ : ∃ S₀ : (Fin (2 * m + 2) → V) → K, ∀ h, S₀ h = α₀ h - B₂ h :=
      ⟨_, fun h => rfl⟩
    have hS₀m : IsMultilinearOn univ S₀ := (hα₀m.sub hB₂m).congr fun h => (hS₀ h).symm
    have hS₀sym : ∀ (π : Equiv.Perm (Fin (2 * m + 2))) h, S₀ (h ∘ π) = S₀ h := by
      refine invariant_of_swap hab (fun u hu h => ?_) (fun h => ?_)
      · rw [hS₀, hS₀, hα₀i u hu, hB₂i u hu]
      · have e1 := hT₂eq h
        simp only [he0, zero_mul, Finset.sum_const_zero, add_zero] at e1
        rw [hS₀, hS₀]
        linear_combination -e1
    refine ⟨hS₀m.toMultilinearMapUniv, fun π h => hS₀sym π h, ?_⟩
    have hdec : DecompOn Set.univ univ (fun h => α h - hS₀m.toMultilinearMapUniv h)
        (polyBound C₂ (Fintype.card ι) + bb) :=
      (hB₂d.add ((decompOn_of_partitionRankLE hbb Set.univ).const_mul (-1))).congr
        fun h _ => by
          rw [IsMultilinearOn.toMultilinearMapUniv_apply, hS₀, hα₀]
          ring
    refine partitionRankLE_of_decompOn hd (hdec.mono ?_)
    have hn1 : Fintype.card ι ≤ polyBound N' (bb + s) :=
      hcard.trans (polyBound_mul (le_polyBound_const N (bb + s))
        ((show s ≤ bb + s by omega).trans (le_polyBound_one _)))
    have e1 := polyBound_add (polyBound_comp (C₂ := C₂) hn1)
      ((show bb ≤ bb + s by omega).trans (le_polyBound_one _))
    have e2 := e1.trans (polyBound_mono (C' := Ci + Cs + C₃)
      ((Nat.le_add_left Cs Ci).trans (Nat.le_add_right _ C₃)) le_rfl)
    unfold polyBound at e2
    rwa [show 1 + (bb + s) = 1 + bb + s by ring] at e2
  · obtain ⟨γ, hγ⟩ : ∃ γ : (Fin (2 * m + 2) → V) →ₘₗ[K] K, γ = α - S + β := ⟨_, rfl⟩
    have hγi : ∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
        ∀ h, γ (h ∘ π) = γ h := by
      intro π hπ h
      simp only [hγ, _root_.add_apply, _root_.sub_apply, hα π hπ, hS π,
        hβ π hπ]
    have hγrel : ∀ h, γ h + γ (h ∘ Equiv.swap (penultPos m) (lastPos m)) = twoBlock σ h := by
      intro h
      simp only [hγ, _root_.add_apply, _root_.sub_apply]
      have e1 := hrel h
      have e2 := hS (Equiv.swap (penultPos m) (lastPos m)) h
      linear_combination e1 - e2 +
        (β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m)) - S h) * h2
    have hγp : PartitionRankLE (⇑γ) (D + bb) := by
      refine partitionRankLE_of_decompOn hd
        (((decompOn_of_partitionRankLE hD Set.univ).add
          (decompOn_of_partitionRankLE hbb Set.univ)).congr fun h _ => ?_)
      simp only [hγ, _root_.add_apply, _root_.sub_apply]
    have hσp := h₃ K V σ γ (D + bb) hσ hγi hγrel hγp
    refine partitionRankLE_mono (by omega) hσp ?_
    have e1 := polyBound_mono (C := C₃) (C' := Ci + Cs + C₃) (r := D + bb) (r' := bb + D)
      (by omega) (by omega)
    unfold polyBound at e1
    rwa [show 1 + (bb + D) = 1 + bb + D by ring] at e1

end B0117
