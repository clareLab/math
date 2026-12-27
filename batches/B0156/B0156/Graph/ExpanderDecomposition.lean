module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import B0156.Graph.Cheeger

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ}

def vertexSet (F : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  F.image Prod.fst ∪ F.image Prod.snd

def inducedEdges (F : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  F.filter fun T => T.1 ∈ S ∧ T.2 ∈ S

def crossingEdges (F : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  F.filter fun T => ¬ (T.1 ∈ S ↔ T.2 ∈ S)

def incidentEdges (F : Finset (Fin n × Fin n)) (x : Fin n) : Finset (Fin n × Fin n) :=
  F.filter fun T => T.1 = x ∨ T.2 = x

def IsExpanderBlock (Λ : ℝ) (F : Finset (Fin n × Fin n)) : Prop :=
  (∀ x ∈ vertexSet F, (F.card : ℝ) / (Λ * (vertexSet F).card) ≤ vertexDegree F x) ∧
    ∀ S, 2 * volume F S ≤ edgeSum F 1 → Λ⁻¹ * volume F S ≤ cutSize F S

noncomputable def decompositionPotential (F : Finset (Fin n × Fin n)) : ℝ :=
  1 + Real.log (vertexSet F).card + 2 * Real.logb 2 (2 * F.card)

def IsBlockPartition (Λ : ℝ) (F : Finset (Fin n × Fin n)) (B : Finset (Finset (Fin n × Fin n)))
    (D : Finset (Fin n × Fin n)) : Prop :=
  (∀ β ∈ B, β ⊆ F ∧ β.Nonempty ∧ IsExpanderBlock Λ β) ∧
    (∀ β ∈ B, ∀ β' ∈ B, β ≠ β' → Disjoint β β') ∧ (∀ β ∈ B, Disjoint β D) ∧ D ⊆ F ∧
    (∀ T ∈ F, T ∈ D ∨ ∃ β ∈ B, T ∈ β) ∧ ∑ β ∈ B, (vertexSet β).card ≤ (vertexSet F).card

variable {F G : Finset (Fin n × Fin n)}

lemma mem_vertexSet {x : Fin n} : x ∈ vertexSet F ↔ ∃ T ∈ F, T.1 = x ∨ T.2 = x := by
  simp only [vertexSet, mem_union, mem_image]
  constructor
  · rintro (⟨T, hT, h⟩ | ⟨T, hT, h⟩)
    · exact ⟨T, hT, Or.inl h⟩
    · exact ⟨T, hT, Or.inr h⟩
  · rintro ⟨T, hT, h | h⟩
    · exact Or.inl ⟨T, hT, h⟩
    · exact Or.inr ⟨T, hT, h⟩

lemma fst_mem_vertexSet {T : Fin n × Fin n} (hT : T ∈ F) : T.1 ∈ vertexSet F :=
  mem_vertexSet.mpr ⟨T, hT, Or.inl rfl⟩

lemma snd_mem_vertexSet {T : Fin n × Fin n} (hT : T ∈ F) : T.2 ∈ vertexSet F :=
  mem_vertexSet.mpr ⟨T, hT, Or.inr rfl⟩

lemma vertexSet_mono (h : F ⊆ G) : vertexSet F ⊆ vertexSet G := fun x hx => by
  obtain ⟨T, hT, hx⟩ := mem_vertexSet.mp hx
  exact mem_vertexSet.mpr ⟨T, h hT, hx⟩

lemma vertexSet_inducedEdges_subset (S : Finset (Fin n)) :
    vertexSet (inducedEdges F S) ⊆ vertexSet F ∩ S := fun x hx => by
  obtain ⟨T, hT, hx⟩ := mem_vertexSet.mp hx
  obtain ⟨hTF, h1, h2⟩ := mem_filter.mp hT
  refine mem_inter.mpr ⟨mem_vertexSet.mpr ⟨T, hTF, hx⟩, ?_⟩
  rcases hx with rfl | rfl
  · exact h1
  · exact h2

lemma eq_empty_of_vertexSet_eq_empty (h : vertexSet F = ∅) : F = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  have := fst_mem_vertexSet hT
  rw [h] at this
  exact notMem_empty _ this

lemma edgeSum_one : edgeSum F 1 = 2 * F.card := by
  unfold edgeSum
  simp only [Pi.one_apply, sum_const, nsmul_eq_mul]
  ring

lemma volume_eq (S : Finset (Fin n)) :
    volume F S = 2 * (inducedEdges F S).card + (crossingEdges F S).card := by
  unfold volume edgeSum inducedEdges crossingEdges
  rw [card_filter, card_filter]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  unfold finsetIndicator
  by_cases h1 : T.1 ∈ S <;> by_cases h2 : T.2 ∈ S <;> norm_num [h1, h2]

lemma cutSize_eq (S : Finset (Fin n)) : cutSize F S = (crossingEdges F S).card := by
  unfold cutSize edgeVariation crossingEdges
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun T _ => ?_
  unfold finsetIndicator
  by_cases h1 : T.1 ∈ S <;> by_cases h2 : T.2 ∈ S <;> simp [h1, h2]

lemma vertexDegree_eq (hF : DistinctPairs F) (x : Fin n) :
    vertexDegree F x = (incidentEdges F x).card := by
  unfold vertexDegree volume edgeSum incidentEdges
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun T hT => ?_
  unfold finsetIndicator
  have hne := hF T hT
  by_cases h1 : T.1 = x <;> by_cases h2 : T.2 = x
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma volume_add_volume_compl (S : Finset (Fin n)) :
    volume F S + volume F Sᶜ = edgeSum F 1 := by
  unfold volume edgeSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  unfold finsetIndicator
  by_cases h1 : T.1 ∈ S <;> by_cases h2 : T.2 ∈ S <;> simp [h1, h2]

lemma card_eq_induced_add_induced_add_crossing (S : Finset (Fin n)) :
    F.card = (inducedEdges F S).card + (inducedEdges F Sᶜ).card + (crossingEdges F S).card := by
  unfold inducedEdges crossingEdges
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    card_eq_sum_ones]
  refine sum_congr rfl fun T _ => ?_
  by_cases h1 : T.1 ∈ S <;> by_cases h2 : T.2 ∈ S <;> simp [h1, h2]

lemma volume_eq_zero_of_subset_compl {S : Finset (Fin n)} (h : ∀ x ∈ vertexSet F, x ∉ S) :
    volume F S = 0 := by
  unfold volume edgeSum
  refine sum_eq_zero fun T hT => ?_
  unfold finsetIndicator
  simp [h _ (fst_mem_vertexSet hT), h _ (snd_mem_vertexSet hT)]

lemma exists_vertex_mem_of_volume_pos {S : Finset (Fin n)} (h : 0 < volume F S) :
    ∃ x ∈ vertexSet F, x ∈ S := by
  by_contra hc
  push Not at hc
  rw [volume_eq_zero_of_subset_compl hc] at h
  exact lt_irrefl _ h

lemma distinctPairs_mono (h : F ⊆ G) (hG : DistinctPairs G) : DistinctPairs F :=
  fun T hT => hG T (h hT)

lemma one_le_decompositionPotential (hF : F.Nonempty) : 1 ≤ decompositionPotential F := by
  unfold decompositionPotential
  obtain ⟨T, hT⟩ := hF
  have hv : (1 : ℝ) ≤ (vertexSet F).card := by
    exact_mod_cast card_pos.mpr ⟨T.1, fst_mem_vertexSet hT⟩
  have he : (1 : ℝ) ≤ 2 * F.card := by
    have : (1 : ℝ) ≤ F.card := by exact_mod_cast card_pos.mpr ⟨T, hT⟩
    linarith
  have h1 : 0 ≤ Real.log (vertexSet F).card := Real.log_nonneg hv
  have h2 : 0 ≤ Real.logb 2 (2 * F.card) := Real.logb_nonneg (by norm_num) he
  linarith

lemma log_sub_one_add_inv_le {v : ℝ} (hv : 1 < v) : Real.log (v - 1) + 1 / v ≤ Real.log v := by
  have hv0 : 0 < v := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (v - 1) / v by positivity)
  rw [Real.log_div (by linarith) hv0.ne'] at h
  have : (v - 1) / v - 1 = -(1 / v) := by rw [sub_div, div_self hv0.ne']; ring
  linarith

lemma decompositionPotential_le_of_subset (hFG : F ⊆ G) (hF : F.Nonempty) :
    decompositionPotential F ≤ decompositionPotential G := by
  unfold decompositionPotential
  obtain ⟨T, hT⟩ := hF
  have hv : (0 : ℝ) < (vertexSet F).card := by
    exact_mod_cast card_pos.mpr ⟨T.1, fst_mem_vertexSet hT⟩
  have hvv : ((vertexSet F).card : ℝ) ≤ (vertexSet G).card := by
    exact_mod_cast card_le_card (vertexSet_mono hFG)
  have he : (0 : ℝ) < 2 * F.card := by
    have : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr ⟨T, hT⟩
    linarith
  have hee : (2 * F.card : ℝ) ≤ 2 * G.card := by
    have : (F.card : ℝ) ≤ G.card := by exact_mod_cast card_le_card hFG
    linarith
  have h1 := Real.log_le_log hv hvv
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) he hee
  linarith

lemma vertexSet_removal_subset (x : Fin n) :
    vertexSet (F.filter fun T => T.1 ≠ x ∧ T.2 ≠ x) ⊆ (vertexSet F).erase x := fun y hy => by
  obtain ⟨T, hT, hy⟩ := mem_vertexSet.mp hy
  obtain ⟨hTF, h1, h2⟩ := mem_filter.mp hT
  refine mem_erase.mpr ⟨?_, mem_vertexSet.mpr ⟨T, hTF, hy⟩⟩
  rcases hy with rfl | rfl
  · exact h1
  · exact h2

lemma potential_removal_le {G' : Finset (Fin n × Fin n)} (hG'F : G' ⊆ F) (hF : F.Nonempty)
    (hvG' : (vertexSet G').card + 1 ≤ (vertexSet F).card) :
    (G'.card : ℝ) * decompositionPotential G' ≤
      F.card * decompositionPotential F - F.card / (vertexSet F).card := by
  have hP1 := one_le_decompositionPotential hF
  obtain ⟨T₀, hT₀⟩ := hF
  have hv1 : (1 : ℝ) ≤ (vertexSet F).card := by
    exact_mod_cast card_pos.mpr ⟨T₀.1, fst_mem_vertexSet hT₀⟩
  have he1 : (1 : ℝ) ≤ F.card := by exact_mod_cast card_pos.mpr ⟨T₀, hT₀⟩
  have hinv : 1 / ((vertexSet F).card : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hv1
  rcases G'.eq_empty_or_nonempty with hG0 | hG0
  · rw [hG0, card_empty, Nat.cast_zero, zero_mul]
    have h1 : (F.card : ℝ) / (vertexSet F).card = F.card * (1 / (vertexSet F).card) := by ring
    have h2 : (F.card : ℝ) * (1 / (vertexSet F).card) ≤ F.card * decompositionPotential F :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · obtain ⟨T₁, hT₁⟩ := hG0
    have hvG'1 : 1 ≤ (vertexSet G').card := card_pos.mpr ⟨T₁.1, fst_mem_vertexSet hT₁⟩
    have hv2 : (1 : ℝ) < (vertexSet F).card := by
      have : 2 ≤ (vertexSet F).card := by omega
      have h2 : (2 : ℝ) ≤ (vertexSet F).card := by exact_mod_cast this
      linarith
    have hlogv : Real.log (vertexSet G').card ≤
        Real.log (vertexSet F).card - 1 / (vertexSet F).card := by
      have h1 : ((vertexSet G').card : ℝ) ≤ (vertexSet F).card - 1 := by
        have : ((vertexSet G').card : ℝ) + 1 ≤ (vertexSet F).card := by exact_mod_cast hvG'
        linarith
      have h0 : (0 : ℝ) < (vertexSet G').card := by exact_mod_cast hvG'1
      have := Real.log_le_log h0 h1
      have := log_sub_one_add_inv_le hv2
      linarith
    have hlogb : Real.logb 2 (2 * G'.card) ≤ Real.logb 2 (2 * F.card) := by
      have h1 : (0 : ℝ) < 2 * G'.card := by
        have : (0 : ℝ) < G'.card := by exact_mod_cast card_pos.mpr ⟨T₁, hT₁⟩
        linarith
      have h2 : (G'.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card hG'F
      exact Real.logb_le_logb_of_le (by norm_num) h1 (by linarith)
    have hP' : decompositionPotential G' ≤
        decompositionPotential F - 1 / (vertexSet F).card := by
      unfold decompositionPotential
      linarith
    have hpos : 0 ≤ decompositionPotential F - 1 / (vertexSet F).card := by linarith
    have hc : (G'.card : ℝ) ≤ F.card := by exact_mod_cast card_le_card hG'F
    have h0 : (0 : ℝ) ≤ G'.card := Nat.cast_nonneg _
    calc (G'.card : ℝ) * decompositionPotential G'
        ≤ G'.card * (decompositionPotential F - 1 / (vertexSet F).card) :=
          mul_le_mul_of_nonneg_left hP' h0
      _ ≤ F.card * (decompositionPotential F - 1 / (vertexSet F).card) :=
          mul_le_mul_of_nonneg_right hc hpos
      _ = F.card * decompositionPotential F - F.card / (vertexSet F).card := by ring

lemma potential_cut_le {S : Finset (Fin n)} (hS1 : 2 * volume F S ≤ edgeSum F 1) :
    ((inducedEdges F S).card : ℝ) * decompositionPotential (inducedEdges F S) ≤
      (inducedEdges F S).card * (decompositionPotential F - 2) := by
  rcases (inducedEdges F S).eq_empty_or_nonempty with h0 | h0
  · rw [h0]
    simp
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  obtain ⟨T₁, hT₁⟩ := h0
  have hsub : inducedEdges F S ⊆ F := filter_subset _ _
  have hc1 : (0 : ℝ) < (inducedEdges F S).card := by exact_mod_cast card_pos.mpr ⟨T₁, hT₁⟩
  have hvol := volume_eq (F := F) S
  have hedge := edgeSum_one (F := F)
  have hle : (2 * (inducedEdges F S).card : ℝ) ≤ F.card := by
    have : (0 : ℝ) ≤ (crossingEdges F S).card := Nat.cast_nonneg _
    linarith
  have hF0 : (0 : ℝ) < F.card := by linarith
  have hlb : Real.logb 2 (2 * (inducedEdges F S).card) ≤ Real.logb 2 (2 * F.card) - 1 := by
    have h1 : Real.logb 2 (2 * F.card) = 1 + Real.logb 2 F.card := by
      rw [Real.logb_mul (by norm_num) hF0.ne', Real.logb_self_eq_one (by norm_num)]
    rw [h1]
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hle
    linarith
  have hv0 : (0 : ℝ) < (vertexSet (inducedEdges F S)).card := by
    exact_mod_cast card_pos.mpr ⟨T₁.1, fst_mem_vertexSet hT₁⟩
  have hvl : Real.log (vertexSet (inducedEdges F S)).card ≤ Real.log (vertexSet F).card := by
    refine Real.log_le_log hv0 ?_
    exact_mod_cast card_le_card (vertexSet_mono hsub)
  unfold decompositionPotential
  linarith

lemma blockPartition_empty (Λ : ℝ) :
    IsBlockPartition Λ (∅ : Finset (Fin n × Fin n)) ∅ ∅ :=
  ⟨fun β hβ => absurd hβ (notMem_empty _), fun β hβ => absurd hβ (notMem_empty _),
    fun β hβ => absurd hβ (notMem_empty _), empty_subset _,
    fun T hT => absurd hT (notMem_empty _), by simp⟩

theorem exists_blockPartition_round {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ (k : ℕ) (F : Finset (Fin n × Fin n)), (vertexSet F).card ≤ k → DistinctPairs F →
      ∃ B D, IsBlockPartition Λ F B D ∧ Λ * D.card ≤ F.card * decompositionPotential F := by
  have hΛ0 : 0 < Λ := by linarith
  intro k
  induction k with
  | zero =>
    intro F hk _
    rw [eq_empty_of_vertexSet_eq_empty (card_eq_zero.mp (Nat.le_zero.mp hk))]
    exact ⟨∅, ∅, blockPartition_empty Λ, by simp⟩
  | succ k ih =>
    intro F hk hF
    rcases F.eq_empty_or_nonempty with hF0 | hne
    · rw [hF0]
      exact ⟨∅, ∅, blockPartition_empty Λ, by simp⟩
    have hP1 := one_le_decompositionPotential hne
    obtain ⟨T₀, hT₀⟩ := hne
    have hv1 : (1 : ℝ) ≤ (vertexSet F).card := by
      exact_mod_cast card_pos.mpr ⟨T₀.1, fst_mem_vertexSet hT₀⟩
    by_cases hlow : ∃ x ∈ vertexSet F, vertexDegree F x < (F.card : ℝ) / (Λ * (vertexSet F).card)
    · obtain ⟨x, hx, hdeg⟩ := hlow
      have hG'F : (F.filter fun T => T.1 ≠ x ∧ T.2 ≠ x) ⊆ F := filter_subset _ _
      have hvG' : (vertexSet (F.filter fun T => T.1 ≠ x ∧ T.2 ≠ x)).card + 1 ≤
          (vertexSet F).card := by
        have := card_le_card (vertexSet_removal_subset (F := F) x)
        rw [card_erase_of_mem hx] at this
        have : 1 ≤ (vertexSet F).card := card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨B, D', ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩, hbd⟩ :=
        ih _ (by omega) (distinctPairs_mono hG'F hF)
      have hdisj : ∀ T ∈ F.filter (fun T => T.1 ≠ x ∧ T.2 ≠ x), T ∉ incidentEdges F x :=
        fun T hT hI => by
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hT
          rcases (mem_filter.mp hI).2 with h | h
          · exact h1 h
          · exact h2 h
      refine ⟨B, D' ∪ incidentEdges F x, ⟨fun β hβ => ?_, hB2, fun β hβ => ?_, ?_, fun T hT => ?_,
        ?_⟩, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hB1 β hβ
        exact ⟨h1.trans hG'F, h2, h3⟩
      · refine disjoint_union_right.mpr ⟨hB3 β hβ, ?_⟩
        rw [disjoint_left]
        exact fun T hT => hdisj T ((hB1 β hβ).1 hT)
      · exact union_subset (hB4.trans hG'F) (filter_subset _ _)
      · by_cases hTx : T.1 = x ∨ T.2 = x
        · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hT, hTx⟩))
        · push Not at hTx
          rcases hB5 T (mem_filter.mpr ⟨hT, hTx⟩) with h | h
          · exact Or.inl (mem_union_left _ h)
          · exact Or.inr h
      · omega
      · have hI : ((incidentEdges F x).card : ℝ) = vertexDegree F x := (vertexDegree_eq hF x).symm
        have hcard : ((D' ∪ incidentEdges F x).card : ℝ) ≤
            D'.card + (incidentEdges F x).card := by
          exact_mod_cast card_union_le _ _
        have hdegΛ : Λ * vertexDegree F x ≤ F.card / (vertexSet F).card := by
          have h1 := mul_lt_mul_of_pos_left hdeg hΛ0
          have h2 : Λ * ((F.card : ℝ) / (Λ * (vertexSet F).card)) =
              F.card / (vertexSet F).card := by
            field_simp
          linarith
        have hmain := potential_removal_le hG'F ⟨T₀, hT₀⟩ hvG'
        calc Λ * ((D' ∪ incidentEdges F x).card : ℝ)
            ≤ Λ * (D'.card + (incidentEdges F x).card) := mul_le_mul_of_nonneg_left hcard hΛ0.le
          _ = Λ * D'.card + Λ * vertexDegree F x := by rw [hI]; ring
          _ ≤ F.card * decompositionPotential F := by linarith
    push Not at hlow
    by_cases hcut : ∃ S, 2 * volume F S ≤ edgeSum F 1 ∧ cutSize F S < Λ⁻¹ * volume F S
    · obtain ⟨S, hS1, hS2⟩ := hcut
      have hG₁F : inducedEdges F S ⊆ F := filter_subset _ _
      have hG₂F : inducedEdges F Sᶜ ⊆ F := filter_subset _ _
      have hCF : crossingEdges F S ⊆ F := filter_subset _ _
      have hcut0 : 0 ≤ cutSize F S := edgeVariation_nonneg _
      have hvolS : 0 < volume F S := by
        by_contra h
        push Not at h
        have : Λ⁻¹ * volume F S ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hΛ0.le) h
        linarith
      have hvolSc : 0 < volume F Sᶜ := by
        have := volume_add_volume_compl (F := F) S
        linarith
      obtain ⟨y, hyF, hyS⟩ := exists_vertex_mem_of_volume_pos hvolSc
      obtain ⟨z, hzF, hzS⟩ := exists_vertex_mem_of_volume_pos hvolS
      have hv₁ : (vertexSet (inducedEdges F S)).card ≤ k := by
        have h1 := card_le_card (vertexSet_inducedEdges_subset (F := F) S)
        have h2 : (vertexSet F ∩ S).card < (vertexSet F).card :=
          card_lt_card ⟨inter_subset_left, fun h => (mem_compl.mp hyS) (mem_inter.mp (h hyF)).2⟩
        omega
      have hv₂ : (vertexSet (inducedEdges F Sᶜ)).card ≤ k := by
        have h1 := card_le_card (vertexSet_inducedEdges_subset (F := F) Sᶜ)
        have h2 : (vertexSet F ∩ Sᶜ).card < (vertexSet F).card :=
          card_lt_card ⟨inter_subset_left, fun h => (mem_compl.mp (mem_inter.mp (h hzF)).2) hzS⟩
        omega
      obtain ⟨B₁, D₁, ⟨h11, h12, h13, h14, h15, h16⟩, hbd₁⟩ :=
        ih _ hv₁ (distinctPairs_mono hG₁F hF)
      obtain ⟨B₂, D₂, ⟨h21, h22, h23, h24, h25, h26⟩, hbd₂⟩ :=
        ih _ hv₂ (distinctPairs_mono hG₂F hF)
      have hd12 : Disjoint (inducedEdges F S) (inducedEdges F Sᶜ) := by
        rw [disjoint_left]
        intro T hT1 hT2
        exact (mem_compl.mp (mem_filter.mp hT2).2.1) (mem_filter.mp hT1).2.1
      have hd1C : Disjoint (inducedEdges F S) (crossingEdges F S) := by
        rw [disjoint_left]
        intro T hT1 hTC
        obtain ⟨-, h1, h2⟩ := mem_filter.mp hT1
        exact (mem_filter.mp hTC).2 ⟨fun _ => h2, fun _ => h1⟩
      have hd2C : Disjoint (inducedEdges F Sᶜ) (crossingEdges F S) := by
        rw [disjoint_left]
        intro T hT2 hTC
        obtain ⟨-, h1, h2⟩ := mem_filter.mp hT2
        exact (mem_filter.mp hTC).2 ⟨fun h => absurd h (mem_compl.mp h1),
          fun h => absurd h (mem_compl.mp h2)⟩
      have hB12 : Disjoint B₁ B₂ := by
        rw [disjoint_left]
        intro β hβ1 hβ2
        obtain ⟨T, hT⟩ := (h11 β hβ1).2.1
        exact disjoint_left.mp hd12 ((h11 β hβ1).1 hT) ((h21 β hβ2).1 hT)
      refine ⟨B₁ ∪ B₂, crossingEdges F S ∪ D₁ ∪ D₂, ⟨fun β hβ => ?_,
        fun β hβ β' hβ' hne => ?_, fun β hβ => ?_, ?_, fun T hT => ?_, ?_⟩, ?_⟩
      · rcases mem_union.mp hβ with h | h
        · exact ⟨(h11 β h).1.trans hG₁F, (h11 β h).2⟩
        · exact ⟨(h21 β h).1.trans hG₂F, (h21 β h).2⟩
      · rcases mem_union.mp hβ with h | h <;> rcases mem_union.mp hβ' with h' | h'
        · exact h12 β h β' h' hne
        · exact disjoint_of_subset_left (h11 β h).1
            (disjoint_of_subset_right (h21 β' h').1 hd12)
        · exact disjoint_of_subset_left (h21 β h).1
            (disjoint_of_subset_right (h11 β' h').1 hd12.symm)
        · exact h22 β h β' h' hne
      · rcases mem_union.mp hβ with h | h
        · refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨?_, h13 β h⟩, ?_⟩
          · exact disjoint_of_subset_left (h11 β h).1 hd1C
          · exact disjoint_of_subset_left (h11 β h).1 (disjoint_of_subset_right h24 hd12)
        · refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩, h23 β h⟩
          · exact disjoint_of_subset_left (h21 β h).1 hd2C
          · exact disjoint_of_subset_left (h21 β h).1 (disjoint_of_subset_right h14 hd12.symm)
      · exact union_subset (union_subset hCF (h14.trans hG₁F)) (h24.trans hG₂F)
      · by_cases h1 : T.1 ∈ S <;> by_cases h2 : T.2 ∈ S
        · rcases h15 T (mem_filter.mpr ⟨hT, h1, h2⟩) with h | ⟨β, hβ, hTβ⟩
          · exact Or.inl (mem_union_left _ (mem_union_right _ h))
          · exact Or.inr ⟨β, mem_union_left _ hβ, hTβ⟩
        · exact Or.inl (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨hT, fun h => h2 (h.mp h1)⟩)))
        · exact Or.inl (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨hT, fun h => h1 (h.mpr h2)⟩)))
        · rcases h25 T (mem_filter.mpr ⟨hT, mem_compl.mpr h1, mem_compl.mpr h2⟩) with
            h | ⟨β, hβ, hTβ⟩
          · exact Or.inl (mem_union_right _ h)
          · exact Or.inr ⟨β, mem_union_right _ hβ, hTβ⟩
      · rw [sum_union hB12]
        have h1 := card_le_card (vertexSet_inducedEdges_subset (F := F) S)
        have h2 := card_le_card (vertexSet_inducedEdges_subset (F := F) Sᶜ)
        have h3 : (vertexSet F ∩ S).card + (vertexSet F ∩ Sᶜ).card = (vertexSet F).card := by
          rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
        omega
      · have hvol := volume_eq (F := F) S
        have hcutC := cutSize_eq (F := F) S
        have hpart := card_eq_induced_add_induced_add_crossing (F := F) S
        have hΛC : Λ * (crossingEdges F S).card ≤
            2 * (inducedEdges F S).card + (crossingEdges F S).card := by
          have := mul_lt_mul_of_pos_left hS2 hΛ0
          rw [← mul_assoc, mul_inv_cancel₀ hΛ0.ne', one_mul, hcutC, hvol] at this
          linarith
        have hcard : ((crossingEdges F S ∪ D₁ ∪ D₂).card : ℝ) ≤
            (crossingEdges F S).card + D₁.card + D₂.card := by
          have h1 := card_union_le (crossingEdges F S ∪ D₁) D₂
          have h2 := card_union_le (crossingEdges F S) D₁
          exact_mod_cast (h1.trans (Nat.add_le_add_right h2 _))
        have hP₂ : ((inducedEdges F Sᶜ).card : ℝ) * decompositionPotential (inducedEdges F Sᶜ) ≤
            (inducedEdges F Sᶜ).card * decompositionPotential F := by
          rcases (inducedEdges F Sᶜ).eq_empty_or_nonempty with h0 | h0
          · rw [h0]
            simp
          · exact mul_le_mul_of_nonneg_left (decompositionPotential_le_of_subset hG₂F h0)
              (Nat.cast_nonneg _)
        have hP₁ := potential_cut_le hS1
        have he : (F.card : ℝ) = (inducedEdges F S).card + (inducedEdges F Sᶜ).card +
            (crossingEdges F S).card := by
          exact_mod_cast hpart
        have hC0 : (0 : ℝ) ≤ (crossingEdges F S).card := Nat.cast_nonneg _
        have hG0 : (0 : ℝ) ≤ (inducedEdges F Sᶜ).card := Nat.cast_nonneg _
        have hG1 : (0 : ℝ) ≤ (inducedEdges F S).card := Nat.cast_nonneg _
        calc Λ * ((crossingEdges F S ∪ D₁ ∪ D₂).card : ℝ)
            ≤ Λ * ((crossingEdges F S).card + D₁.card + D₂.card) :=
              mul_le_mul_of_nonneg_left hcard hΛ0.le
          _ = Λ * (crossingEdges F S).card + Λ * D₁.card + Λ * D₂.card := by ring
          _ ≤ F.card * decompositionPotential F := by
              rw [he]
              nlinarith
    · push Not at hcut
      refine ⟨{F}, ∅, ⟨fun β hβ => ?_, fun β hβ β' hβ' hne => ?_,
        fun β _ => disjoint_empty_right _, empty_subset _,
        fun T hT => Or.inr ⟨F, mem_singleton_self F, hT⟩, ?_⟩, ?_⟩
      · rw [mem_singleton.mp hβ]
        exact ⟨subset_refl F, ⟨T₀, hT₀⟩, fun x hx => hlow x hx, fun S hS => hcut S hS⟩
      · exact absurd ((mem_singleton.mp hβ).trans (mem_singleton.mp hβ').symm) hne
      · rw [sum_singleton]
      · rw [card_empty, Nat.cast_zero, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

theorem exists_blockDecomposition {Λ : ℝ} (hΛ : 1 ≤ Λ) {F₀ : Finset (Fin n × Fin n)}
    (hF₀ : DistinctPairs F₀) (hP : ∀ F ⊆ F₀, decompositionPotential F ≤ Λ / 2) :
    ∀ (m : ℕ) (F : Finset (Fin n × Fin n)), F ⊆ F₀ → F.card ≤ m →
      ∃ B : Finset (Finset (Fin n × Fin n)),
        (∀ β ∈ B, β ⊆ F ∧ β.Nonempty ∧ IsExpanderBlock Λ β) ∧
        (∀ β ∈ B, ∀ β' ∈ B, β ≠ β' → Disjoint β β') ∧ (∀ T ∈ F, ∃ β ∈ B, T ∈ β) ∧
        ∑ β ∈ B, (vertexSet β).card ≤ (vertexSet F).card * (Nat.log 2 F.card + 1) := by
  have hΛ0 : 0 < Λ := by linarith
  intro m
  induction m with
  | zero =>
    intro F _ hm
    rw [card_eq_zero.mp (Nat.le_zero.mp hm)]
    exact ⟨∅, fun β hβ => absurd hβ (notMem_empty _), fun β hβ => absurd hβ (notMem_empty _),
      fun T hT => absurd hT (notMem_empty _), by simp⟩
  | succ m ih =>
    intro F hF hm
    obtain ⟨B₀, D, ⟨h01, h02, h03, h04, h05, h06⟩, hbd⟩ :=
      exists_blockPartition_round hΛ _ F le_rfl (distinctPairs_mono hF hF₀)
    have hD2 : 2 * D.card ≤ F.card := by
      have h1 := hP F hF
      have h2 : (F.card : ℝ) * decompositionPotential F ≤ F.card * (Λ / 2) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have h3 : Λ * (2 * D.card - F.card : ℝ) ≤ 0 := by nlinarith
      have h4 : (2 * D.card - F.card : ℝ) ≤ 0 := by
        by_contra h
        push Not at h
        have := mul_pos hΛ0 h
        linarith
      have : (2 * D.card : ℝ) ≤ F.card := by linarith
      exact_mod_cast this
    rcases D.eq_empty_or_nonempty with hD0 | hD0
    · refine ⟨B₀, h01, h02, fun T hT => ?_, ?_⟩
      · rcases h05 T hT with h | h
        · rw [hD0] at h
          exact absurd h (notMem_empty _)
        · exact h
      · calc ∑ β ∈ B₀, (vertexSet β).card ≤ (vertexSet F).card := h06
          _ ≤ (vertexSet F).card * (Nat.log 2 F.card + 1) := Nat.le_mul_of_pos_right _ (by omega)
    · have hD1 : 1 ≤ D.card := card_pos.mpr hD0
      obtain ⟨B₁, h11, h12, h13, h14⟩ := ih D (h04.trans hF) (by omega)
      have hB : Disjoint B₀ B₁ := by
        rw [disjoint_left]
        intro β hβ0 hβ1
        obtain ⟨T, hT⟩ := (h01 β hβ0).2.1
        exact disjoint_left.mp (h03 β hβ0) hT ((h11 β hβ1).1 hT)
      refine ⟨B₀ ∪ B₁, fun β hβ => ?_, fun β hβ β' hβ' hne => ?_, fun T hT => ?_, ?_⟩
      · rcases mem_union.mp hβ with h | h
        · exact h01 β h
        · exact ⟨(h11 β h).1.trans h04, (h11 β h).2⟩
      · rcases mem_union.mp hβ with h | h <;> rcases mem_union.mp hβ' with h' | h'
        · exact h02 β h β' h' hne
        · exact disjoint_of_subset_right (h11 β' h').1 (h03 β h)
        · exact (disjoint_of_subset_right (h11 β h).1 (h03 β' h')).symm
        · exact h12 β h β' h' hne
      · rcases h05 T hT with h | ⟨β, hβ, hTβ⟩
        · obtain ⟨β, hβ, hTβ⟩ := h13 T h
          exact ⟨β, mem_union_right _ hβ, hTβ⟩
        · exact ⟨β, mem_union_left _ hβ, hTβ⟩
      · rw [sum_union hB]
        have hlog : Nat.log 2 D.card + 1 ≤ Nat.log 2 F.card := by
          rw [← Nat.log_mul_base (by norm_num) (by omega)]
          exact Nat.log_mono_right (by omega)
        have hv : (vertexSet D).card ≤ (vertexSet F).card :=
          card_le_card (vertexSet_mono h04)
        have h5 : (vertexSet D).card * (Nat.log 2 D.card + 1) ≤
            (vertexSet F).card * Nat.log 2 F.card := Nat.mul_le_mul hv hlog
        calc ∑ β ∈ B₀, (vertexSet β).card + ∑ β ∈ B₁, (vertexSet β).card
            ≤ (vertexSet F).card + (vertexSet F).card * Nat.log 2 F.card := by omega
          _ = (vertexSet F).card * (Nat.log 2 F.card + 1) := by ring

lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

lemma decompositionPotential_le_log (hn : 1 ≤ n) (F : Finset (Fin n × Fin n)) :
    decompositionPotential F ≤ 8 * Real.log (2 * n) := by
  have hl2 := two_thirds_lt_log_two
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog2n : Real.log (2 * n) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) (by linarith)
  unfold decompositionPotential
  rcases F.eq_empty_or_nonempty with h0 | ⟨T, hT⟩
  · rw [h0]
    simp only [vertexSet, image_empty, union_empty, card_empty, Nat.cast_zero, Real.log_zero,
      mul_zero, Real.logb_zero]
    linarith
  have hv0 : (0 : ℝ) < (vertexSet F).card := by
    exact_mod_cast card_pos.mpr ⟨T.1, fst_mem_vertexSet hT⟩
  have hvn : ((vertexSet F).card : ℝ) ≤ n := by
    have := card_le_univ (vertexSet F)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : (0 : ℝ) < 2 * F.card := by
    have : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr ⟨T, hT⟩
    linarith
  have hen : (2 * F.card : ℝ) ≤ 2 * n ^ 2 := by
    have := card_le_univ F
    rw [Fintype.card_prod, Fintype.card_fin] at this
    have h : (F.card : ℝ) ≤ n * n := by exact_mod_cast this
    nlinarith
  have h1 : Real.log (vertexSet F).card ≤ Real.log n := Real.log_le_log hv0 hvn
  have h2 : Real.log (2 * F.card) ≤ Real.log 2 + 2 * Real.log n := by
    have := Real.log_le_log he0 hen
    have e : Real.log (2 * (n : ℝ) ^ 2) = Real.log 2 + 2 * Real.log n := by
      rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos (by linarith) 2)), Real.log_pow]
      push_cast
      ring
    linarith
  have hl2pos : 0 < Real.log 2 := by linarith
  have h3 : Real.logb 2 (2 * F.card) ≤ 1 + 3 * Real.log n := by
    rw [Real.logb, div_le_iff₀ hl2pos]
    nlinarith
  linarith

theorem exists_expanderDecomposition (hn : 2 ≤ n) {F₀ : Finset (Fin n × Fin n)}
    (hF₀ : DistinctPairs F₀) : ∃ B : Finset (Finset (Fin n × Fin n)),
      (∀ β ∈ B, β ⊆ F₀ ∧ β.Nonempty ∧ IsExpanderBlock (16 * Real.log (2 * n)) β) ∧
      (∀ β ∈ B, ∀ β' ∈ B, β ≠ β' → Disjoint β β') ∧ (∀ T ∈ F₀, ∃ β ∈ B, T ∈ β) ∧
      (∑ β ∈ B, ((vertexSet β).card : ℝ)) ≤ 3 * Real.log (2 * n) * (vertexSet F₀).card := by
  have hl2 := two_thirds_lt_log_two
  have hn1 : (1 : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog2n : Real.log (2 * n) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) (by linarith)
  have hΛ : 1 ≤ 16 * Real.log (2 * n) := by linarith
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_blockDecomposition hΛ hF₀
    (fun F _ => by have := decompositionPotential_le_log (by omega) F; linarith) _ F₀
    (subset_refl _) le_rfl
  refine ⟨B, h1, h2, h3, ?_⟩
  have hL : ((Nat.log 2 F₀.card + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * n) := by
    rcases F₀.eq_empty_or_nonempty with h0 | h0
    · rw [h0, card_empty, Nat.log_zero_right]
      norm_num
      linarith
    · have hc : F₀.card ≠ 0 := (card_pos.mpr h0).ne'
      have hpow := Nat.pow_log_le_self 2 hc
      have hcn : F₀.card ≤ n * n := by
        have := card_le_univ F₀
        rwa [Fintype.card_prod, Fintype.card_fin] at this
      have hpr : ((2 : ℝ) ^ Nat.log 2 F₀.card) ≤ (n : ℝ) ^ 2 := by
        have : 2 ^ Nat.log 2 F₀.card ≤ n * n := hpow.trans hcn
        have h' : ((2 ^ Nat.log 2 F₀.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'
        nlinarith
      have hlg := Real.log_le_log (by positivity) hpr
      rw [Real.log_pow, Real.log_pow] at hlg
      push_cast at hlg ⊢
      have hL0 : (0 : ℝ) ≤ Nat.log 2 F₀.card := Nat.cast_nonneg _
      nlinarith
  have h4' : (∑ β ∈ B, ((vertexSet β).card : ℝ)) ≤
      (vertexSet F₀).card * ((Nat.log 2 F₀.card + 1 : ℕ) : ℝ) := by
    have : ((∑ β ∈ B, (vertexSet β).card : ℕ) : ℝ) ≤
        (((vertexSet F₀).card * (Nat.log 2 F₀.card + 1) : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at this ⊢
    exact this
  have hv0 : (0 : ℝ) ≤ (vertexSet F₀).card := Nat.cast_nonneg _
  calc (∑ β ∈ B, ((vertexSet β).card : ℝ))
      ≤ (vertexSet F₀).card * ((Nat.log 2 F₀.card + 1 : ℕ) : ℝ) := h4'
    _ ≤ (vertexSet F₀).card * (3 * Real.log (2 * n)) := mul_le_mul_of_nonneg_left hL hv0
    _ = 3 * Real.log (2 * n) * (vertexSet F₀).card := by ring

end B0156
