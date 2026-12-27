module

public import B0156.Graph.Cheeger
public import B0156.Graph.ExpanderDecomposition
public import B0156.Reduction.Restriction
public import B0156.Sampling.BlockSparsifier

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

section Embedding

variable (W : Finset (Fin n))

noncomputable def vertexEmbedding : Fin W.card ↪ Fin n := (W.orderEmbOfFin rfl).toEmbedding

lemma vertexEmbedding_mem (t : Fin W.card) : vertexEmbedding W t ∈ W :=
  W.orderEmbOfFin_mem rfl t

lemma exists_vertexEmbedding_eq {x : Fin n} (hx : x ∈ W) : ∃ t, vertexEmbedding W t = x := by
  have h : x ∈ Set.range (W.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hx
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht⟩

lemma map_vertexEmbedding : univ.map (vertexEmbedding W) = W := by
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨t, -, rfl⟩
    exact vertexEmbedding_mem W t
  · intro hx
    obtain ⟨t, ht⟩ := exists_vertexEmbedding_eq W hx
    exact ⟨t, mem_univ t, ht⟩

noncomputable def pullbackEdges (F : Finset (Fin n × Fin n)) : Finset (Fin W.card × Fin W.card) :=
  univ.filter fun T => (vertexEmbedding W T.1, vertexEmbedding W T.2) ∈ F

lemma mem_pullbackEdges {F : Finset (Fin n × Fin n)} {T : Fin W.card × Fin W.card} :
    T ∈ pullbackEdges W F ↔ (vertexEmbedding W T.1, vertexEmbedding W T.2) ∈ F := by
  simp [pullbackEdges]

lemma map_pullbackEdges {F : Finset (Fin n × Fin n)} (hF : ∀ T ∈ F, T.1 ∈ W ∧ T.2 ∈ W) :
    (pullbackEdges W F).map ((vertexEmbedding W).prodMap (vertexEmbedding W)) = F := by
  ext T
  rw [mem_map]
  constructor
  · rintro ⟨T', hT', rfl⟩
    exact (mem_pullbackEdges W).mp hT'
  · intro hT
    obtain ⟨a, ha⟩ := exists_vertexEmbedding_eq W (hF T hT).1
    obtain ⟨b, hb⟩ := exists_vertexEmbedding_eq W (hF T hT).2
    refine ⟨(a, b), (mem_pullbackEdges W).mpr ?_, ?_⟩
    · rw [ha, hb]
      exact hT
    · simp only [Function.Embedding.coe_prodMap, Prod.map_apply, ha, hb]

lemma card_pullbackEdges {F : Finset (Fin n × Fin n)} (hF : ∀ T ∈ F, T.1 ∈ W ∧ T.2 ∈ W) :
    (pullbackEdges W F).card = F.card := by
  conv_rhs => rw [← map_pullbackEdges W hF]
  rw [card_map]

end Embedding

lemma mem_vertexSet_of_mem {F : Finset (Fin n × Fin n)} {T : Fin n × Fin n} (hT : T ∈ F) :
    T.1 ∈ vertexSet F ∧ T.2 ∈ vertexSet F :=
  ⟨fst_mem_vertexSet hT, snd_mem_vertexSet hT⟩

theorem energy_le_of_expansion {Λ : ℝ} (hΛ : 0 < Λ) {F : Finset (Fin n × Fin n)}
    (W : Finset (Fin n)) (hFW : ∀ T ∈ F, T.1 ∈ W ∧ T.2 ∈ W)
    (hdeg : ∀ x ∈ W, (F.card : ℝ) / (Λ * W.card) ≤ vertexDegree F x)
    (hcut : ∀ S, 2 * volume F S ≤ edgeSum F 1 → Λ⁻¹ * volume F S ≤ cutSize F S)
    (g : Fin W.card → ℝ) :
    F.card / (2 * Λ ^ 3 * W.card) / W.card * energy (completeWeight W.card) g ≤
      energy (symmetricWeight (pullbackEdges W F) 1) g := by
  have hsym : energy (symmetricWeight (pullbackEdges W F) 1) g =
      2 * edgeEnergy (pullbackEdges W F) g := by
    rw [energy_symmetricWeight]
    unfold edgeEnergy
    simp only [Pi.one_apply, one_mul]
  rw [hsym]
  have hE0 : 0 ≤ edgeEnergy (pullbackEdges W F) g := edgeEnergy_nonneg g
  rcases Nat.eq_zero_or_pos W.card with hv | hv
  · have h0 : energy (completeWeight W.card) g = 0 := by
      unfold energy
      have : IsEmpty (Fin W.card) := by
        rw [hv]
        infer_instance
      simp
    rw [h0, mul_zero]
    linarith
  have : Nonempty (Fin W.card) := ⟨⟨0, hv⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℝ, ∀ t, f (vertexEmbedding W t) = g t :=
    ⟨fun x => g (Function.invFun (vertexEmbedding W) x), fun t => by
      simp only
      rw [Function.leftInverse_invFun (vertexEmbedding W).injective t]⟩
  obtain ⟨c, hc⟩ := exists_center_vertex_bound (F := F) (φ := Λ⁻¹)
    (d := F.card / (Λ * W.card)) (inv_nonneg.mpr hΛ.le) hcut hdeg f
  have hW : ∑ x ∈ W, (f x - c) ^ 2 = ∑ t, (g t - c) ^ 2 := by
    conv_lhs => rw [← map_vertexEmbedding W]
    rw [sum_map]
    simp only [hf]
  have hEF : edgeEnergy F f = edgeEnergy (pullbackEdges W F) g := by
    have h1 : edgeEnergy F f =
        edgeEnergy ((pullbackEdges W F).map ((vertexEmbedding W).prodMap (vertexEmbedding W)))
          f := by
      rw [map_pullbackEdges W hFW]
    rw [h1]
    unfold edgeEnergy
    rw [sum_map]
    simp only [Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, hf]
  rw [hW, hEF] at hc
  have hJ : energy (completeWeight W.card) g ≤ 2 * W.card * ∑ t, (g t - c) ^ 2 := by
    unfold energy
    rw [sum_sum_completeWeight_mul _ fun x => by ring]
    have h := sum_sum_sq_sub (univ : Finset (Fin W.card)) (fun t => g t - c)
    simp only [sub_sub_sub_cancel_right, card_univ, Fintype.card_fin] at h
    rw [h]
    nlinarith [sq_nonneg (∑ t, (g t - c))]
  have hvr : (0 : ℝ) < W.card := Nat.cast_pos.mpr hv
  have hΛ' : Λ ≠ 0 := hΛ.ne'
  have hv' : (W.card : ℝ) ≠ 0 := hvr.ne'
  have hcoef : 0 ≤ F.card / (2 * Λ ^ 3 * W.card) / W.card := by positivity
  calc F.card / (2 * Λ ^ 3 * W.card) / W.card * energy (completeWeight W.card) g ≤
        F.card / (2 * Λ ^ 3 * W.card) / W.card * (2 * W.card * ∑ t, (g t - c) ^ 2) :=
        mul_le_mul_of_nonneg_left hJ hcoef
    _ = F.card / (Λ * W.card) * Λ⁻¹ ^ 2 * ∑ t, (g t - c) ^ 2 := by
        field_simp
    _ ≤ _ := hc

theorem energy_le_of_isExpanderBlock {Λ : ℝ} (hΛ : 0 < Λ) {F : Finset (Fin n × Fin n)}
    (hF : IsExpanderBlock Λ F) (g : Fin (vertexSet F).card → ℝ) :
    F.card / (2 * Λ ^ 3 * (vertexSet F).card) / (vertexSet F).card *
        energy (completeWeight (vertexSet F).card) g ≤
      energy (symmetricWeight (pullbackEdges (vertexSet F) F) 1) g :=
  energy_le_of_expansion hΛ (vertexSet F) (fun _ hT => mem_vertexSet_of_mem hT) hF.1 hF.2 g

end B0156
