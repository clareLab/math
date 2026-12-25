module

public import B0126.LogRatio.Achievability.Values
public import B0073.Code.Schedule
public import B0126.LogRatio.Construction.Properties

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

variable (p k) in
def colorStage (g : ℕ) : ℕ :=
  if g < earlyCount p k then g + 1
  else if g < lateStart p k then earlyCount p k + 2 * pathLength k + 1
  else earlyCount p k + 2 * pathLength k + 2 + g

variable (p k) in
def earlyColor (a : Fin (earlyCount p k)) : Fin (fieldOrder p k) :=
  ⟨a.val, a.isLt.trans_le earlyCount_le_fieldOrder⟩

variable (p k) in
def lateColor (a : Fin (earlyCount p k)) : Fin (fieldOrder p k) :=
  ⟨lateStart p k + a.val, by
    have := a.isLt
    have := lateStart_add_earlyCount (p := p) (k := k)
    omega⟩

variable (p k) in
def edgeDirection : Edge p k → Bool
  | .inl x => decide ((colorIndex p k (.inl x.1.1)).val ≤ x.1.2.val)
  | .inr (.inl (π, _)) => π.2.1
  | .inr (.inr _) => true

variable (p k) in
def edgeVector : Edge p k → Message p k
  | .inl x => if IsMiddle p k (colorIndex p k (.inl x.1.1)).val ∧ IsMiddle p k x.1.2.val then 0
      else vertexFunction p k (.inl x.1.1) (label p k x.1.2)
  | .inr (.inl (π, _)) =>
      if π.2.1 then vertexFunction p k π.1.1 (label p k (earlyColor p k π.2.2))
      else vertexFunction p k π.1.1 (label p k (lateColor p k π.2.2))
  | .inr (.inr (d, _)) => unitVector p k d

variable (p k) in
def edgeStage : Edge p k → ℕ
  | .inl x => colorStage p k (min (colorIndex p k (.inl x.1.1)).val x.1.2.val)
  | .inr (.inl (π, t)) =>
      if π.2.1 then earlyCount p k + 1 + t.val else earlyCount p k + 2 * pathLength k - t.val
  | .inr (.inr (_, b)) =>
      if b then 0 else earlyCount p k + 2 * pathLength k + 2 + fieldOrder p k

variable (p k) in
def knowledgeAt (v : Vertex p k) (μ : ℕ) : Submodule (codingField p k) (Message p k) :=
  (network p k).earlierKnowledge Prod.fst (edgeDirection p k) (edgeVector p k) (edgeStage p k) v μ

theorem knowledgeAt_mono (v : Vertex p k) {μ ν : ℕ} (h : μ ≤ ν) :
    knowledgeAt p k v μ ≤ knowledgeAt p k v ν := by
  unfold knowledgeAt
  exact Network.earlierKnowledge_mono (N := network p k) (owner := Prod.fst)
    (direction := edgeDirection p k) (vector := edgeVector p k) (stage := edgeStage p k) v h

theorem mem_knowledgeAt_of_stage_lt (e : Edge p k) {μ : ℕ} (h : edgeStage p k e < μ) :
    edgeVector p k e ∈ knowledgeAt p k
      (if edgeDirection p k e then (edgeEnds p k e).2 else (edgeEnds p k e).1) μ :=
  Network.vector_mem_earlierKnowledge h

theorem baseRight_edgeAt_inr (hk : 2 ≤ k) (r : RightVertex p k) (t : Fin (fieldOrder p k)) :
    baseRight p k (edgeAt p k (.inr r) t) = r :=
  Sum.inr_injective (neighbor_neighbor hk (.inr r) t)

theorem vertexFunction_mem_knowledgeAt_of_lt (hk : 2 ≤ k) (v : BaseVertex p k)
    (t : Fin (fieldOrder p k)) (hdel : ¬IsDeletedCell p k (colorIndex p k v).val t.val)
    (hlt : t.val < (colorIndex p k v).val)
    (hmid : ¬(IsMiddle p k (colorIndex p k v).val ∧ IsMiddle p k t.val)) {μ : ℕ}
    (hμ : colorStage p k t.val < μ) :
    vertexFunction p k v (label p k t) ∈ knowledgeAt p k (.inl v) μ := by
  rcases v with l | r
  · let e : Edge p k := .inl ⟨(l, t), hdel⟩
    have hs : edgeStage p k e < μ := by
      show colorStage p k (min _ _) < μ
      rwa [min_eq_right hlt.le]
    have h := mem_knowledgeAt_of_stage_lt e hs
    have hd : edgeDirection p k e = false := by
      simp only [e, edgeDirection, decide_eq_false_iff_not, not_le]
      exact hlt
    have hv : edgeVector p k e = vertexFunction p k (.inl l) (label p k t) := by
      simp only [e, edgeVector]
      exact ite_eq_right hmid
    rw [hd, hv] at h
    exact h
  · have hdel' : ¬IsDeleted p k (edgeAt p k (.inr r) t) :=
      (isDeleted_edgeAt (.inr r) t).not.mpr hdel
    let e : Edge p k := .inl ⟨edgeAt p k (.inr r) t, hdel'⟩
    have hg : colorIndex p k (.inl (edgeAt p k (.inr r) t).1) = t :=
      colorIndex_inl_leftNeighborVertex r t
    have hs : edgeStage p k e < μ := by
      show colorStage p k (min (colorIndex p k (.inl (edgeAt p k (.inr r) t).1)).val
        (colorIndex p k (.inr r)).val) < μ
      rwa [hg, min_eq_left hlt.le]
    have h := mem_knowledgeAt_of_stage_lt e hs
    have hd : edgeDirection p k e = true := by
      show decide ((colorIndex p k (.inl (edgeAt p k (.inr r) t).1)).val ≤
        (colorIndex p k (.inr r)).val) = true
      rw [hg, decide_eq_true_iff]
      exact hlt.le
    have hv : edgeVector p k e = vertexFunction p k (.inr r) (label p k t) := by
      show (if IsMiddle p k (colorIndex p k (.inl (edgeAt p k (.inr r) t).1)).val ∧
          IsMiddle p k (colorIndex p k (.inr r)).val then 0
        else vertexFunction p k (.inl (edgeAt p k (.inr r) t).1)
          (label p k (colorIndex p k (.inr r)))) = _
      rw [hg, ite_eq_right fun h => hmid ⟨h.2, h.1⟩]
      exact vertexFunction_neighbor hk (.inr r) t
    rw [hd, hv] at h
    have hr : (edgeEnds p k e).2 = .inl (.inr r) :=
      congrArg (fun x => Sum.inl (Sum.inr x)) (baseRight_edgeAt_inr hk r t)
    simp only [↓reduceIte] at h
    rwa [hr] at h

theorem unitVector_mem_knowledgeAt (d : Demand p k) :
    unitVector p k d ∈ knowledgeAt p k (.inl (earlyEnd p k d)) 1 :=
  mem_knowledgeAt_of_stage_lt (.inr (.inr (d, true))) (by simp [edgeStage])

theorem earlyEnd_edgeAt (hk : 2 ≤ k) (v : BaseVertex p k) (t : Fin (fieldOrder p k))
    (hv : (colorIndex p k v).val < earlyCount p k) (hd : IsDeleted p k (edgeAt p k v t)) :
    earlyEnd p k ⟨_, hd⟩ = v := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  rcases v with l | r
  · show (if (colorIndex p k (.inl l)).val < earlyCount p k then _ else _) = _
    rw [ite_eq_left hv]
    rfl
  · have hc := (isDeleted_edgeAt (.inr r) t).mp hd
    have hg : colorIndex p k (.inl (edgeAt p k (.inr r) t).1) = t :=
      colorIndex_inl_leftNeighborVertex r t
    show (if (colorIndex p k (.inl (edgeAt p k (.inr r) t).1)).val < earlyCount p k then _
      else _) = _
    rw [hg, ite_eq_right (by unfold IsDeletedCell at hc; omega)]
    exact congrArg Sum.inr (baseRight_edgeAt_inr hk r t)

theorem vertexFunction_mem_knowledgeAt_early (hk : 2 ≤ k) (v : BaseVertex p k)
    (hv : (colorIndex p k v).val < earlyCount p k) (y : codingField p k) :
    vertexFunction p k v y ∈ knowledgeAt p k (.inl v) ((colorIndex p k v).val + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  rw [vertexFunction_early hk hv]
  refine mem_of_nodes (S := (earlyNodes p k (colorIndex p k v).val).map (label p k).toEmbedding)
    ?_ (earlyFunction_mem hk hv v) (fun σ hσ => ?_) y
  · rw [Finset.card_map, card_earlyNodes hk hv]
    omega
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hσ
    show earlyFunction p k _ v (label p k t) ∈ _
    rcases lt_trichotomy t.val (colorIndex p k v).val with h | h | h
    · have e : earlyFunction p k (colorIndex p k v).val v (label p k t) =
          vertexFunction p k v (label p k t) := by
        rw [vertexFunction_early hk hv]
        rfl
      rw [e]
      refine vertexFunction_mem_knowledgeAt_of_lt hk v t ?_ h ?_ ?_
      · unfold IsDeletedCell
        omega
      · intro hm
        unfold IsMiddle at hm
        omega
      · unfold colorStage
        rw [ite_eq_left (by omega)]
        omega
    · rw [show t = colorIndex p k v from Fin.ext h, earlyFunction_apply_self hk v hv]
      exact Submodule.zero_mem _
    · have hc : IsDeletedCell p k (colorIndex p k v).val t.val := by
        rcases (Finset.mem_filter.mp ht).2 with h' | h'
        · omega
        · exact h'
      have hd : IsDeleted p k (edgeAt p k v t) := (isDeleted_edgeAt v t).mpr hc
      rw [earlyFunction_apply_deleted hk v hv hd]
      have hm := unitVector_mem_knowledgeAt (p := p) (k := k) ⟨_, hd⟩
      rw [earlyEnd_edgeAt hk v t hv hd] at hm
      exact knowledgeAt_mono _ (by omega) hm

theorem vertexFunction_mem_knowledgeAt_middle (hk : 2 ≤ k) (v : BaseVertex p k)
    (hv : IsMiddle p k (colorIndex p k v).val) (t : Fin (fieldOrder p k))
    (ht : ¬IsMiddle p k t.val) :
    vertexFunction p k v (label p k t) ∈
      knowledgeAt p k (.inl v) (earlyCount p k + 2 * pathLength k + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hL := three_le_pathLength hk
  have hv' := hv
  unfold IsMiddle at hv' ht
  by_cases hte : t.val < earlyCount p k
  · refine vertexFunction_mem_knowledgeAt_of_lt hk v t ?_ (by omega) ?_ ?_
    · unfold IsDeletedCell
      omega
    · intro hm
      unfold IsMiddle at hm
      omega
    · unfold colorStage
      rw [ite_eq_left hte]
      omega
  · have htq := t.isLt
    let a : Fin (earlyCount p k) := ⟨t.val - lateStart p k, by omega⟩
    let π : PathIndex p k := (⟨v, hv⟩, false, a)
    let e : Edge p k := .inr (.inl (π, ⟨0, by omega⟩))
    have hs : edgeStage p k e < earlyCount p k + 2 * pathLength k + 1 := by
      simp only [e, π, edgeStage, Bool.false_eq_true, ↓reduceIte]
      omega
    have h := mem_knowledgeAt_of_stage_lt e hs
    have ha : lateColor p k a = t := Fin.ext (by simp only [lateColor, a]; omega)
    have hv2 : edgeVector p k e = vertexFunction p k v (label p k t) := by
      simp only [e, π, edgeVector, Bool.false_eq_true, ↓reduceIte, ha]
    have hr : (if edgeDirection p k e then (edgeEnds p k e).2 else (edgeEnds p k e).1) =
        .inl v := by
      simp [e, π, edgeDirection, edgeEnds, pathVertex]
    rw [hv2, hr] at h
    exact h

theorem hubSpan_le_knowledgeAt (hk : 2 ≤ k) :
    hubSpan p k ≤ knowledgeAt p k (hub p k) (earlyCount p k + pathLength k + 1) := by
  have hL := three_le_pathLength hk
  rw [hubSpan, Submodule.span_le]
  rintro x ⟨u, t, hu, hu', ht, rfl⟩
  let π : PathIndex p k := (⟨u, hu, hu'⟩, true, ⟨t.val, ht⟩)
  let e : Edge p k := .inr (.inl (π, ⟨pathLength k - 1, by omega⟩))
  have hs : edgeStage p k e < earlyCount p k + pathLength k + 1 := by
    simp only [e, π, edgeStage, ↓reduceIte]
    omega
  have h := mem_knowledgeAt_of_stage_lt e hs
  have hv : edgeVector p k e = vertexFunction p k u (label p k t) := by
    simp only [e, π, edgeVector, ↓reduceIte]
    rfl
  have hr : (if edgeDirection p k e then (edgeEnds p k e).2 else (edgeEnds p k e).1) =
      hub p k := by
    simp only [e, π, edgeDirection, edgeEnds, ↓reduceIte]
    rw [Nat.sub_add_cancel (by omega), pathVertex_pathLength]
  rw [hv, hr] at h
  exact h

theorem vertexFunction_mem_knowledgeAt_late (hk : 2 ≤ k) (v : BaseVertex p k)
    (hv : lateStart p k ≤ (colorIndex p k v).val) (y : codingField p k) :
    vertexFunction p k v y ∈ knowledgeAt p k (.inl v) (colorStage p k (colorIndex p k v).val) := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hgq := (colorIndex p k v).isLt
  refine mem_of_nodes (S := (Finset.univ.filter fun t : Fin (fieldOrder p k) =>
      (colorIndex p k v).val - lateStart p k ≤ t.val ∧ t.val < (colorIndex p k v).val).map
        (label p k).toEmbedding) ?_ (vertexFunction_mem hk v) (fun σ hσ => ?_) y
  · rw [Finset.card_map, card_filter_interval _ _ _ (by omega) hgq.le]
    omega
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hσ
    have ht' := (Finset.mem_filter.mp ht).2
    refine vertexFunction_mem_knowledgeAt_of_lt hk v t ?_ ht'.2 ?_ ?_
    · unfold IsDeletedCell
      omega
    · intro hm
      unfold IsMiddle at hm
      omega
    · unfold colorStage
      split_ifs <;> omega

theorem vertexFunction_mem_knowledgeAt_sender (hk : 2 ≤ k) (u : BaseVertex p k)
    (t : Fin (fieldOrder p k))
    (hmid : ¬(IsMiddle p k (colorIndex p k u).val ∧ IsMiddle p k t.val)) :
    vertexFunction p k u (label p k t) ∈
      knowledgeAt p k (.inl u) (colorStage p k (colorIndex p k u).val) := by
  by_cases h1 : (colorIndex p k u).val < earlyCount p k
  · have := vertexFunction_mem_knowledgeAt_early hk u h1 (label p k t)
    unfold colorStage
    rwa [ite_eq_left h1]
  · by_cases h2 : (colorIndex p k u).val < lateStart p k
    · have hm : IsMiddle p k (colorIndex p k u).val := ⟨by omega, h2⟩
      have := vertexFunction_mem_knowledgeAt_middle hk u hm t fun h => hmid ⟨hm, h⟩
      unfold colorStage
      rwa [ite_eq_right h1, ite_eq_left h2]
    · exact vertexFunction_mem_knowledgeAt_late hk u (by omega) _

theorem lateStart_le_colorIndex_lateEnd (hk : 2 ≤ k) (d : Demand p k) :
    lateStart p k ≤ (colorIndex p k (lateEnd p k d)).val := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hd := d.2
  unfold IsDeleted IsDeletedCell at hd
  unfold lateEnd
  split_ifs with h
  · rw [show colorIndex p k (.inr (baseRight p k d.1)) = d.1.2 from
      colorIndex_inr_rightNeighborVertex d.1.1 d.1.2]
    omega
  · omega

theorem neighbor_lateEnd (hk : 2 ≤ k) (d : Demand p k) :
    neighbor p k (lateEnd p k d) (colorIndex p k (earlyEnd p k d)) = earlyEnd p k d := by
  unfold lateEnd earlyEnd
  split_ifs with h
  · exact neighbor_neighbor hk (.inl d.1.1) d.1.2
  · show Sum.inr (baseRight p k (d.1.1, colorIndex p k (.inr (baseRight p k d.1)))) =
      Sum.inr (baseRight p k d.1)
    rw [show colorIndex p k (.inr (baseRight p k d.1)) = d.1.2 from
      colorIndex_inr_rightNeighborVertex d.1.1 d.1.2]

theorem unitVector_eq_vertexFunction_lateEnd (hk : 2 ≤ k) (d : Demand p k) :
    unitVector p k d =
      vertexFunction p k (lateEnd p k d) (label p k (colorIndex p k (earlyEnd p k d))) := by
  rw [← vertexFunction_neighbor hk (lateEnd p k d) (colorIndex p k (earlyEnd p k d)),
    neighbor_lateEnd hk, vertexFunction_earlyEnd hk]

theorem edgeVector_mem_knowledgeAt (hk : 2 ≤ k) (e : Edge p k) :
    edgeVector p k e ∈ knowledgeAt p k
      (if edgeDirection p k e then (edgeEnds p k e).1 else (edgeEnds p k e).2)
      (edgeStage p k e) := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hL := three_le_pathLength hk
  rcases e with ⟨⟨l, j⟩, hx⟩ | ⟨⟨v, b, a⟩, t⟩ | ⟨d, b⟩
  · by_cases hm : IsMiddle p k (colorIndex p k (.inl l)).val ∧ IsMiddle p k j.val
    · have hv : edgeVector p k (.inl ⟨(l, j), hx⟩) = 0 := by
        simp only [edgeVector]
        exact ite_eq_left hm
      rw [hv]
      exact Submodule.zero_mem _
    · have hv : edgeVector p k (.inl ⟨(l, j), hx⟩) = vertexFunction p k (.inl l) (label p k j) := by
        simp only [edgeVector]
        exact ite_eq_right hm
      rw [hv]
      by_cases hij : (colorIndex p k (.inl l)).val ≤ j.val
      · have hd : edgeDirection p k (.inl ⟨(l, j), hx⟩) = true := by
          simp only [edgeDirection, decide_eq_true_iff]
          exact hij
        have hs : edgeStage p k (.inl ⟨(l, j), hx⟩) =
            colorStage p k (colorIndex p k (.inl l)).val := by
          simp only [edgeStage]
          rw [min_eq_left hij]
        rw [hd, hs]
        exact vertexFunction_mem_knowledgeAt_sender hk (.inl l) j hm
      · have hd : edgeDirection p k (.inl ⟨(l, j), hx⟩) = false := by
          simp only [edgeDirection, decide_eq_false_iff_not]
          exact hij
        have hs : edgeStage p k (.inl ⟨(l, j), hx⟩) = colorStage p k j.val := by
          simp only [edgeStage]
          rw [min_eq_right (by omega)]
        rw [hd, hs, ← vertexFunction_neighbor hk (.inl l) j]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmem := vertexFunction_mem_knowledgeAt_sender hk (neighbor p k (.inl l) j)
          (colorIndex p k (.inl l)) (by rw [colorIndex_neighbor]; exact fun h => hm ⟨h.2, h.1⟩)
        rw [colorIndex_neighbor] at hmem
        exact hmem
  · let π : PathIndex p k := (v, b, a)
    cases b
    · have hv : edgeVector p k (.inr (.inl ((v, false, a), t))) =
          vertexFunction p k v.1 (label p k (lateColor p k a)) := by
        simp only [edgeVector, Bool.false_eq_true, ↓reduceIte]
      have hs : edgeStage p k (.inr (.inl ((v, false, a), t))) =
          earlyCount p k + 2 * pathLength k - t.val := by
        simp only [edgeStage, Bool.false_eq_true, ↓reduceIte]
      have hd : edgeDirection p k (.inr (.inl ((v, false, a), t))) = false := rfl
      rw [hv, hs, hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      show _ ∈ knowledgeAt p k (pathVertex p k (v, false, a) (t.val + 1)) _
      by_cases ht : t.val + 1 = pathLength k
      · rw [ht, pathVertex_pathLength]
        refine knowledgeAt_mono _ (by omega) (hubSpan_le_knowledgeAt hk ?_)
        exact vertexFunction_mem_hubSpan hk v.2.1 v.2.2 _
      · let e' : Edge p k := .inr (.inl ((v, false, a), ⟨t.val + 1, by omega⟩))
        have hs' : edgeStage p k e' < earlyCount p k + 2 * pathLength k - t.val := by
          simp only [e', edgeStage, Bool.false_eq_true, ↓reduceIte]
          omega
        exact mem_knowledgeAt_of_stage_lt e' hs'
    · have hv : edgeVector p k (.inr (.inl ((v, true, a), t))) =
          vertexFunction p k v.1 (label p k (earlyColor p k a)) := by
        simp only [edgeVector, ↓reduceIte]
      have hs : edgeStage p k (.inr (.inl ((v, true, a), t))) = earlyCount p k + 1 + t.val := by
        simp only [edgeStage, ↓reduceIte]
      have hd : edgeDirection p k (.inr (.inl ((v, true, a), t))) = true := rfl
      rw [hv, hs, hd]
      simp only [↓reduceIte]
      show _ ∈ knowledgeAt p k (pathVertex p k (v, true, a) t.val) _
      obtain ⟨m, hm⟩ : ∃ m, m = t.val := ⟨_, rfl⟩
      rcases m with _ | m
      · rw [← hm]
        have h0 : pathVertex p k (v, true, a) 0 = .inl v.1 := by simp [pathVertex]
        rw [h0]
        have hva := v.2
        refine vertexFunction_mem_knowledgeAt_of_lt hk v.1 (earlyColor p k a) ?_ ?_ ?_ ?_
        · unfold IsDeletedCell
          simp only [earlyColor]
          omega
        · simp only [earlyColor]
          omega
        · rintro ⟨-, hm2⟩
          unfold IsMiddle at hm2
          simp only [earlyColor] at hm2
          omega
        · show colorStage p k a.val < _
          unfold colorStage
          rw [ite_eq_left a.isLt]
          omega
      · rw [← hm]
        let e' : Edge p k := .inr (.inl ((v, true, a), ⟨m, by omega⟩))
        have hs' : edgeStage p k e' < earlyCount p k + 1 + (m + 1) := by
          simp only [e', edgeStage, ↓reduceIte]
          omega
        exact mem_knowledgeAt_of_stage_lt e' hs'
  · cases b
    · have hs : edgeStage p k (.inr (.inr (d, false))) =
          earlyCount p k + 2 * pathLength k + 2 + fieldOrder p k := by
        simp only [edgeStage, Bool.false_eq_true, ↓reduceIte]
      rw [hs]
      show unitVector p k d ∈ knowledgeAt p k (.inl (lateEnd p k d)) _
      rw [unitVector_eq_vertexFunction_lateEnd hk]
      have hg := lateStart_le_colorIndex_lateEnd hk d
      have hq := (colorIndex p k (lateEnd p k d)).isLt
      refine knowledgeAt_mono _ ?_ (vertexFunction_mem_knowledgeAt_late hk _ hg _)
      unfold colorStage
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    · exact Network.single_mem_earlierKnowledge (d, 0) _

theorem network_achievesRate (hk : 2 ≤ k) :
    (network p k).AchievesRate (codingField p k) 1 1 := by
  refine ⟨(network p k).scheduledCode (edgeDirection p k) (edgeVector p k) (edgeStage p k),
    Network.isLinearCode_scheduledCode (fun e => edgeVector_mem_knowledgeAt hk e) (fun j => ?_),
    fun e => ?_⟩
  · obtain ⟨d, a⟩ := j
    refine ⟨.inr (.inr (d, false)), rfl, ?_⟩
    rw [Subsingleton.elim a 0]
    rfl
  · exact le_of_eq (Network.load_scheduledCode (N := network p k) (F := codingField p k)
      (edgeDirection p k) (edgeVector p k) (edgeStage p k) e)

end

end Construction

end B0126.LogRatio
