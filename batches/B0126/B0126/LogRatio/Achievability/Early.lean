module

public import B0126.LogRatio.Achievability.Degree

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

variable (p k) in
abbrev Message : Type := Demand p k × Fin 1 → codingField p k

variable (p k) in
def unitVector (d : Demand p k) : Message p k := Pi.single (d, 0) 1

variable (p k) in
def neighbor : BaseVertex p k → Fin (fieldOrder p k) → BaseVertex p k
  | .inl l, t => .inr (baseRight p k (l, t))
  | .inr r, t => .inl (leftNeighborVertex r.1 (label p k t ^ baseOrder p k))

variable (p k) in
def edgeAt : BaseVertex p k → Fin (fieldOrder p k) → LeftVertex p k × Fin (fieldOrder p k)
  | .inl l, t => (l, t)
  | .inr r, t => (leftNeighborVertex r.1 (label p k t ^ baseOrder p k), colorIndex p k (.inr r))

theorem colorIndex_neighbor (v : BaseVertex p k) (t : Fin (fieldOrder p k)) :
    colorIndex p k (neighbor p k v t) = t := by
  rcases v with l | r
  · exact colorIndex_inr_rightNeighborVertex l t
  · exact colorIndex_inl_leftNeighborVertex r t

theorem neighbor_neighbor (hk : 2 ≤ k) (v : BaseVertex p k) (t : Fin (fieldOrder p k)) :
    neighbor p k (neighbor p k v t) (colorIndex p k v) = v := by
  rcases v with l | r
  · show Sum.inl (leftNeighborVertex (baseRight p k (l, t)).1
      (label p k (colorIndex p k (.inl l)) ^ baseOrder p k)) = Sum.inl l
    rw [← color_eq_of_colorIndex_inl rfl]
    exact congrArg Sum.inl (leftNeighborVertex_rightNeighborVertex hk l _)
  · show Sum.inr (rightNeighborVertex (leftNeighborVertex r.1 _).1
      (label p k (colorIndex p k (.inr r)))) = Sum.inr r
    rw [← color_eq_of_colorIndex_inr rfl]
    exact congrArg Sum.inr (rightNeighborVertex_leftNeighborVertex hk r _)

omit [Fact p.Prime] in
theorem isDeletedCell_comm (i j : ℕ) : IsDeletedCell p k i j ↔ IsDeletedCell p k j i := by
  unfold IsDeletedCell
  tauto

theorem isDeleted_edgeAt (v : BaseVertex p k) (t : Fin (fieldOrder p k)) :
    IsDeleted p k (edgeAt p k v t) ↔ IsDeletedCell p k (colorIndex p k v).val t.val := by
  rcases v with l | r
  · rfl
  · show IsDeletedCell p k (colorIndex p k (.inl (leftNeighborVertex r.1
      (label p k t ^ baseOrder p k)))).val (colorIndex p k (.inr r)).val ↔
        IsDeletedCell p k (colorIndex p k (.inr r)).val t.val
    rw [colorIndex_inl_leftNeighborVertex]
    exact isDeletedCell_comm _ _

variable (p k) in
def earlyNodes (n : ℕ) : Finset (Fin (fieldOrder p k)) :=
  Finset.univ.filter fun t => t.val ≤ n ∨ IsDeletedCell p k n t.val

theorem card_earlyNodes (hk : 2 ≤ k) {n : ℕ} (hn : n < earlyCount p k) :
    (earlyNodes p k n).card = earlyCount p k := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hset : earlyNodes p k n =
      (Finset.univ.filter fun t : Fin (fieldOrder p k) => 0 ≤ t.val ∧ t.val < n + 1) ∪
        (Finset.univ.filter fun t : Fin (fieldOrder p k) =>
          fieldOrder p k + n + 1 - earlyCount p k ≤ t.val ∧ t.val < fieldOrder p k) := by
    have key : ∀ t : Fin (fieldOrder p k), (t.val ≤ n ∨ IsDeletedCell p k n t.val) ↔
        ((0 ≤ t.val ∧ t.val < n + 1) ∨
          (fieldOrder p k + n + 1 - earlyCount p k ≤ t.val ∧ t.val < fieldOrder p k)) := by
      intro t
      have := t.isLt
      simp only [IsDeletedCell]
      omega
    ext t
    simp only [earlyNodes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact key t
  rw [hset, Finset.card_union_of_disjoint, card_filter_interval _ _ _ (by omega) (by omega),
    card_filter_interval _ _ _ (by omega) le_rfl]
  · omega
  · rw [Finset.disjoint_filter]
    intro t _ h
    omega

variable (p k) in
def labelNat (n : ℕ) : codingField p k :=
  if h : n < fieldOrder p k then label p k ⟨n, h⟩ else 0

theorem labelNat_val (t : Fin (fieldOrder p k)) : labelNat p k t.val = label p k t := by
  unfold labelNat
  rw [dite_eq_left t.isLt]

variable (p k) in
def earlyFunction (n : ℕ) (v : BaseVertex p k) : codingField p k → Message p k :=
  interpolation ((earlyNodes p k n).map (label p k).toEmbedding) fun x =>
    if _h : ((label p k).symm x).val < n then
      earlyFunction ((label p k).symm x).val (neighbor p k v ((label p k).symm x))
        (labelNat p k n)
    else if h' : IsDeleted p k (edgeAt p k v ((label p k).symm x)) then
      unitVector p k ⟨_, h'⟩
    else 0
termination_by n

theorem earlyFunction_mem (hk : 2 ≤ k) {n : ℕ} (hn : n < earlyCount p k) (v : BaseVertex p k) :
    earlyFunction p k n v ∈
      polynomialMaps (codingField p k) (Message p k) (earlyCount p k - 1) := by
  rw [earlyFunction]
  refine interpolation_mem ?_ _
  rw [Finset.card_map, card_earlyNodes hk hn]
  have := (earlyCount_bounds (p := p) hk).2.2.2
  omega

theorem earlyFunction_apply (n : ℕ) (v : BaseVertex p k) {t : Fin (fieldOrder p k)}
    (ht : t ∈ earlyNodes p k n) :
    earlyFunction p k n v (label p k t) =
      if _h : t.val < n then earlyFunction p k t.val (neighbor p k v t) (labelNat p k n)
      else if h' : IsDeleted p k (edgeAt p k v t) then unitVector p k ⟨_, h'⟩ else 0 := by
  have hm : label p k t ∈ (earlyNodes p k n).map (label p k).toEmbedding :=
    Finset.mem_map_equiv.mpr (by rwa [Equiv.symm_apply_apply])
  rw [earlyFunction, interpolation_apply_of_mem _ hm]
  simp only [Equiv.symm_apply_apply]

theorem earlyFunction_apply_lt (n : ℕ) (v : BaseVertex p k) {t : Fin (fieldOrder p k)}
    (ht : t.val < n) :
    earlyFunction p k n v (label p k t) =
      earlyFunction p k t.val (neighbor p k v t) (labelNat p k n) := by
  rw [earlyFunction_apply n v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ht.le⟩),
    dite_eq_left ht]

theorem earlyFunction_apply_self (hk : 2 ≤ k) (v : BaseVertex p k)
    (hv : (colorIndex p k v).val < earlyCount p k) :
    earlyFunction p k (colorIndex p k v).val v (label p k (colorIndex p k v)) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  rw [earlyFunction_apply _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl le_rfl⟩),
    dite_eq_right (lt_irrefl _), dite_eq_right]
  rw [isDeleted_edgeAt]
  unfold IsDeletedCell
  omega

theorem earlyFunction_apply_deleted (hk : 2 ≤ k) (v : BaseVertex p k)
    (hv : (colorIndex p k v).val < earlyCount p k) {t : Fin (fieldOrder p k)}
    (hd : IsDeleted p k (edgeAt p k v t)) :
    earlyFunction p k (colorIndex p k v).val v (label p k t) = unitVector p k ⟨_, hd⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  have hc := (isDeleted_edgeAt v t).mp hd
  have hlt : ¬t.val < (colorIndex p k v).val := by
    unfold IsDeletedCell at hc
    omega
  rw [earlyFunction_apply _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hc⟩),
    dite_eq_right hlt, dite_eq_left hd]

theorem earlyFunction_symm (hk : 2 ≤ k) (u : BaseVertex p k) (t : Fin (fieldOrder p k))
    (hu : (colorIndex p k u).val < earlyCount p k) (ht : t.val < earlyCount p k) :
    earlyFunction p k (colorIndex p k u).val u (label p k t) =
      earlyFunction p k t.val (neighbor p k u t) (label p k (colorIndex p k u)) := by
  rcases lt_trichotomy t.val (colorIndex p k u).val with h | h | h
  · rw [earlyFunction_apply_lt _ u h, labelNat_val]
  · have htu : t = colorIndex p k u := Fin.ext h
    subst htu
    have h0 := earlyFunction_apply_self hk (neighbor p k u (colorIndex p k u))
      (by rw [colorIndex_neighbor]; exact hu)
    rw [colorIndex_neighbor] at h0
    rw [earlyFunction_apply_self hk u hu, h0]
  · have e := earlyFunction_apply_lt t.val (neighbor p k u t) (t := colorIndex p k u) h
    rw [neighbor_neighbor hk, labelNat_val] at e
    exact e.symm

end

end Construction

end B0126.LogRatio
