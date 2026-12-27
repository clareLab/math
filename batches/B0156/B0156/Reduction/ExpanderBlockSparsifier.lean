module

public import B0156.Reduction.BlockRestriction

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

lemma two_le_card_vertexSet {F : Finset (Fin n × Fin n)} (hF : DistinctPairs F)
    (hne : F.Nonempty) : 2 ≤ (vertexSet F).card := by
  obtain ⟨T, hT⟩ := hne
  have hsub : ({T.1, T.2} : Finset (Fin n)) ⊆ vertexSet F := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fst_mem_vertexSet hT
    · exact snd_mem_vertexSet hT
  have hc := card_le_card hsub
  rwa [card_pair (hF T hT)] at hc

lemma energy_symmetricWeight_le {v : ℕ} (E : Finset (Fin v × Fin v)) {w w' : Fin v × Fin v → ℝ}
    (h : ∀ T ∈ E, w T ≤ w' T) (f : Fin v → ℝ) :
    energy (symmetricWeight E w) f ≤ energy (symmetricWeight E w') f := by
  rw [energy_symmetricWeight, energy_symmetricWeight]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun T hT =>
    mul_le_mul_of_nonneg_right (h T hT) (sq_nonneg _)) (by norm_num)

theorem exists_expanderBlock_sparsifier {k : ℕ} {K C : ℝ} (hK : 1 ≤ K) (hC : 0 < C)
    (hCB : ∀ v, ComparisonBound v K C) (α β : Fin k → ℝ)
    (hαβ : ∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) (L : Finset (Fin n)) {Λ : ℝ}
    (hΛ : 0 < Λ) (F : Finset (Fin n × Fin n)) (hFL : ∀ T ∈ F, T.1 ∈ L ∧ T.2 ∉ L)
    (hFne : F.Nonempty) (hF : IsExpanderBlock Λ F) (w₀ : Fin n × Fin n → ℝ)
    (hw₀ : ∀ T ∈ F, 1 ≤ w₀ T ∧ w₀ T ≤ 2) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ℓ : ℕ} (hℓ : 64 * C * K ^ 2 * Λ ^ 3 * (vertexSet F).card < 2 ^ ℓ) :
    ∃ w, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) F w₀ w ε ∧
      (supportCard F w : ℝ) ≤ 288 * (ℓ + 1) *
        (max 1 (64 * C * K ^ 2 * Λ ^ 3 * (vertexSet F).card) *
            Real.log (4 * (k + 1) * (ℓ + 1)) +
          (6 * max 1 (64 * C * K ^ 2 * Λ ^ 3 * (vertexSet F).card) + 4 * 2 ^ ℓ) *
            Real.log ((vertexSet F).card + 1)) / ε ^ 2 + 1 := by
  classical
  have hdist : DistinctPairs F := fun T hT h => (hFL T hT).2 (h ▸ (hFL T hT).1)
  have hv2 := two_le_card_vertexSet hdist hFne
  have hv : 0 < (vertexSet F).card := by omega
  have hvr : (0 : ℝ) < (vertexSet F).card := Nat.cast_pos.mpr hv
  have hFW : ∀ T ∈ F, T.1 ∈ vertexSet F ∧ T.2 ∈ vertexSet F := fun T hT =>
    mem_vertexSet_of_mem hT
  have : Nonempty (Fin (vertexSet F).card) := ⟨⟨0, hv⟩⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Finset (Fin (vertexSet F).card),
      L' = univ.filter fun t => vertexEmbedding (vertexSet F) t ∈ L := ⟨_, rfl⟩
  have hmemL' : ∀ t, t ∈ L' ↔ vertexEmbedding (vertexSet F) t ∈ L := fun t => by
    rw [hL']
    simp
  have hE : ∀ T ∈ pullbackEdges (vertexSet F) F, T.1 ∈ L' ∧ T.2 ∉ L' := fun T hT => by
    have h := hFL _ ((mem_pullbackEdges _).mp hT)
    rw [hmemL', hmemL']
    exact h
  have hcardE := card_pullbackEdges (vertexSet F) hFW
  have hEne : (pullbackEdges (vertexSet F) F).Nonempty := by
    rw [← card_pos, hcardE]
    exact card_pos.mpr hFne
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hFne
  have hγ0 : (0 : ℝ) < F.card / (2 * Λ ^ 3 * (vertexSet F).card) := by positivity
  have hℓ' : 32 * C * K ^ 2 * (pullbackEdges (vertexSet F) F).card <
      2 ^ ℓ * (F.card / (2 * Λ ^ 3 * (vertexSet F).card)) := by
    rw [hcardE, mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hℓ hFc]
  obtain ⟨w', hw', hcount⟩ := exists_block_sparsifier hv L' hK (hCB _) hC α β hαβ
    (pullbackEdges (vertexSet F) F) hE hEne
    (fun T => w₀ (vertexEmbedding (vertexSet F) T.1, vertexEmbedding (vertexSet F) T.2))
    (fun T hT => ⟨by linarith [(hw₀ _ ((mem_pullbackEdges _).mp hT)).1],
      (hw₀ _ ((mem_pullbackEdges _).mp hT)).2⟩) hγ0
    (fun g => (energy_le_of_isExpanderBlock hΛ hF g).trans (energy_symmetricWeight_le _
      (fun T hT => (hw₀ _ ((mem_pullbackEdges _).mp hT)).1) g)) hε hε1 hℓ'
  have eY : 32 * C * K ^ 2 * (pullbackEdges (vertexSet F) F).card /
      (F.card / (2 * Λ ^ 3 * (vertexSet F).card)) =
        64 * C * K ^ 2 * Λ ^ 3 * (vertexSet F).card := by
    rw [hcardE]
    field_simp
    ring
  rw [eY] at hcount
  obtain ⟨wF, hwFdef⟩ : ∃ wF : Fin n × Fin n → ℝ, wF = fun T => if T ∈ F then
      w' (Function.invFun (vertexEmbedding (vertexSet F)) T.1,
        Function.invFun (vertexEmbedding (vertexSet F)) T.2) else 0 := ⟨_, rfl⟩
  have hinv : ∀ t, Function.invFun (vertexEmbedding (vertexSet F))
      (vertexEmbedding (vertexSet F) t) = t := fun t =>
    Function.leftInverse_invFun (vertexEmbedding (vertexSet F)).injective t
  have hwF : ∀ a b, wF (vertexEmbedding (vertexSet F) a, vertexEmbedding (vertexSet F) b) =
      w' (a, b) := fun a b => by
    rw [hwFdef]
    by_cases h : (vertexEmbedding (vertexSet F) a, vertexEmbedding (vertexSet F) b) ∈ F
    · simp only [h, ↓reduceIte, hinv]
    · simp only [h, ↓reduceIte]
      exact (hw'.2.1 (a, b) fun h' => h ((mem_pullbackEdges _).mp h')).symm
  refine ⟨wF, ⟨fun T => ?_, fun T hT => ?_, fun ν ψ => ?_⟩, ?_⟩
  · rw [hwFdef]
    simp only
    split_ifs
    · exact hw'.1 _
    · exact le_refl 0
  · rw [hwFdef]
    simp only [hT, ↓reduceIte]
  · have hs : (fun t => twoValued L (α ν) (β ν) (vertexEmbedding (vertexSet F) t)) =
        twoValued L' (α ν) (β ν) := by
      funext t
      simp only [twoValued, hmemL']
    have h2 : (fun T : Fin (vertexSet F).card × Fin (vertexSet F).card =>
        wF (vertexEmbedding (vertexSet F) T.1, vertexEmbedding (vertexSet F) T.2)) = w' := by
      funext T
      exact hwF T.1 T.2
    have key := exchangeForm_bounds_of_slices (vertexEmbedding (vertexSet F))
      (twoValued L (α ν) (β ν)) (pullbackEdges (vertexSet F) F) w₀ wF (ε := ε)
      (fun φ => by
        rw [hs, h2]
        exact hw'.2.2 ν φ) ψ
    rwa [map_pullbackEdges _ hFW] at key
  · have hsub : (F.filter fun T => wF T ≠ 0) ⊆
        ((pullbackEdges (vertexSet F) F).filter fun T => w' T ≠ 0).map
          ((vertexEmbedding (vertexSet F)).prodMap (vertexEmbedding (vertexSet F))) := by
      intro T hT
      obtain ⟨hTF, hT0⟩ := mem_filter.mp hT
      obtain ⟨a, ha⟩ := exists_vertexEmbedding_eq (vertexSet F) (hFW T hTF).1
      obtain ⟨b, hb⟩ := exists_vertexEmbedding_eq (vertexSet F) (hFW T hTF).2
      have hTab : T = (vertexEmbedding (vertexSet F) a, vertexEmbedding (vertexSet F) b) := by
        rw [ha, hb]
      rw [mem_map]
      refine ⟨(a, b), mem_filter.mpr ⟨(mem_pullbackEdges _).mpr ?_, ?_⟩, ?_⟩
      · rw [← hTab]
        exact hTF
      · rw [← hwF, ← hTab]
        exact hT0
      · simp only [Function.Embedding.coe_prodMap, Prod.map_apply]
        exact hTab.symm
    have hle : supportCard F wF ≤ supportCard (pullbackEdges (vertexSet F) F) w' := by
      unfold supportCard
      exact (card_le_card hsub).trans (card_map _).le
    calc (supportCard F wF : ℝ) ≤ supportCard (pullbackEdges (vertexSet F) F) w' := by
          exact_mod_cast hle
      _ ≤ _ := hcount

end B0156
