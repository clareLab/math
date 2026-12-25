module

public import B0126.LogRatio.Achievability.Early

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

variable (p k) in
abbrev Coefficient : Type := Column p k → Message p k

variable (p k) in
def earlyValue (v : BaseVertex p k) : codingField p k → Message p k :=
  earlyFunction p k (colorIndex p k v).val v

variable (p k) in
def rowFunction (i : Fin (fieldOrder p k)) (y : codingField p k) : Coefficient p k :=
  fun col => ∑ l : LeftFiber p k i, leftInverse p k i y col l • earlyValue p k (.inl l.1) y

variable (p k) in
def columnFunction (j : Fin (fieldOrder p k)) (ξ : codingField p k) : Coefficient p k :=
  fun col => ∑ r : RightFiber p k j, rightInverse p k j ξ col r • earlyValue p k (.inr r.1) ξ

variable (p k) in
def interpolationDegree : ℕ := earlyCount p k - 1 + degreeBound p k

theorem earlyValue_mem (hk : 2 ≤ k) {v : BaseVertex p k}
    (hv : (colorIndex p k v).val < earlyCount p k) :
    earlyValue p k v ∈ polynomialMaps (codingField p k) (Message p k) (earlyCount p k - 1) :=
  earlyFunction_mem hk hv v

theorem rowFunction_mem (hk : 2 ≤ k) {i : Fin (fieldOrder p k)} (hi : i.val < earlyCount p k) :
    rowFunction p k i ∈
      polynomialMaps (codingField p k) (Coefficient p k) (interpolationDegree p k) := by
  refine pi_mem fun col => sum_fun_mem _ _ fun l _ => ?_
  have h := smul_mem (leftInverse_mem i col l)
    (earlyValue_mem hk (v := .inl l.1) (by rw [l.2]; exact hi))
  rw [interpolationDegree, add_comm]
  exact h

theorem columnFunction_mem (hk : 2 ≤ k) {j : Fin (fieldOrder p k)} (hj : j.val < earlyCount p k) :
    columnFunction p k j ∈
      polynomialMaps (codingField p k) (Coefficient p k) (interpolationDegree p k) := by
  refine pi_mem fun col => sum_fun_mem _ _ fun r _ => ?_
  have h := smul_mem (rightInverse_mem j col r)
    (earlyValue_mem hk (v := .inr r.1) (by rw [r.2]; exact hj))
  rw [interpolationDegree, add_comm]
  exact h

theorem sum_leftTransform_rowFunction (hk : 2 ≤ k) (i : Fin (fieldOrder p k))
    (y : codingField p k) (l : LeftFiber p k i) :
    ∑ col, leftTransform p k i y l col • rowFunction p k i y col = earlyValue p k (.inl l.1) y :=
  sum_smul_sum_of_mul_eq_one (leftInverse_mul hk i y).2 (fun l => earlyValue p k (.inl l.1) y) l

theorem sum_rightTransform_columnFunction (hk : 2 ≤ k) (j : Fin (fieldOrder p k))
    (ξ : codingField p k) (r : RightFiber p k j) :
    ∑ col, rightTransform p k j ξ r col • columnFunction p k j ξ col =
      earlyValue p k (.inr r.1) ξ :=
  sum_smul_sum_of_mul_eq_one (rightInverse_mul hk j ξ).2 (fun r => earlyValue p k (.inr r.1) ξ) r

theorem eq_of_leftTransform (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) (y : codingField p k)
    {c c' : Coefficient p k}
    (h : ∀ l, ∑ col, leftTransform p k i y l col • c col =
      ∑ col, leftTransform p k i y l col • c' col) : c = c' := by
  funext col
  rw [← sum_smul_sum_of_mul_eq_one (leftInverse_mul hk i y).1 c col,
    ← sum_smul_sum_of_mul_eq_one (leftInverse_mul hk i y).1 c' col]
  simp_rw [h]

theorem rowFunction_eq_columnFunction (hk : 2 ≤ k) {i j : Fin (fieldOrder p k)}
    (hi : i.val < earlyCount p k) (hj : j.val < earlyCount p k) :
    rowFunction p k i (label p k j) = columnFunction p k j (label p k i) := by
  refine eq_of_leftTransform hk i (label p k j) fun l => ?_
  rw [sum_leftTransform_rowFunction hk]
  simp_rw [leftTransform_eq_rightTransform hk i j l]
  rw [sum_rightTransform_columnFunction hk]
  have hl : colorIndex p k (.inl l.1) = i := l.2
  have h := earlyFunction_symm hk (.inl l.1) j (by rw [hl]; exact hi) hj
  unfold earlyValue
  rw [h, hl, (fiberEquiv hk i j l).2]
  rfl

variable (p k) in
def interpolationNodes : Finset (codingField p k) :=
  (Finset.univ.filter fun t : Fin (fieldOrder p k) =>
    t.val < earlyCount p k + degreeBound p k).map (label p k).toEmbedding

theorem card_interpolationNodes (hk : 2 ≤ k) :
    (interpolationNodes p k).card = interpolationDegree p k + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := earlyCount_bounds (p := p) hk
  rw [interpolationNodes, Finset.card_map, Fin.card_filter_val_lt, interpolationDegree]
  omega

theorem label_mem_interpolationNodes {t : Fin (fieldOrder p k)}
    (ht : t.val < earlyCount p k + degreeBound p k) : label p k t ∈ interpolationNodes p k :=
  Finset.mem_map_equiv.mpr (by
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)

variable (p k) in
def cornerValue (x y : codingField p k) : Coefficient p k :=
  if ((label p k).symm x).val < earlyCount p k then rowFunction p k ((label p k).symm x) y
  else if ((label p k).symm y).val < earlyCount p k then
    columnFunction p k ((label p k).symm y) x
  else 0

variable (p k) in
def extension (x y : codingField p k) : Coefficient p k :=
  ∑ α ∈ interpolationNodes p k, lagrangeBasis (interpolationNodes p k) α x •
    ∑ β ∈ interpolationNodes p k, lagrangeBasis (interpolationNodes p k) β y • cornerValue p k α β

theorem extension_comm (x y : codingField p k) :
    extension p k x y = ∑ β ∈ interpolationNodes p k, lagrangeBasis (interpolationNodes p k) β y •
      ∑ α ∈ interpolationNodes p k,
        lagrangeBasis (interpolationNodes p k) α x • cornerValue p k α β := by
  unfold extension
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

theorem sum_lagrangeBasis_smul_of_mem {W : Type*} [AddCommGroup W]
    [Module (codingField p k) W] {S : Finset (codingField p k)} {x : codingField p k}
    (hx : x ∈ S) (w : codingField p k → W) :
    ∑ α ∈ S, lagrangeBasis S α x • w α = w x := by
  rw [Finset.sum_eq_single x (fun σ _ hne => by rw [lagrangeBasis_of_ne hne hx, zero_smul])
    (fun hn => absurd hx hn), lagrangeBasis_self hx, one_smul]

theorem extension_mem_right (hk : 2 ≤ k) (x : codingField p k) :
    (fun y => extension p k x y) ∈
      polynomialMaps (codingField p k) (Coefficient p k) (interpolationDegree p k) := by
  unfold extension
  refine sum_fun_mem _ _ fun α _ => ?_
  refine Submodule.smul_mem _ (lagrangeBasis (interpolationNodes p k) α x) ?_
  refine sum_fun_mem _ _ fun β hβ => ?_
  have := smul_mem (lagrangeBasis_mem hβ (card_interpolationNodes hk))
    (const_mem (F := codingField p k) 0 (cornerValue p k α β))
  rwa [Nat.add_zero] at this

theorem extension_mem_left (hk : 2 ≤ k) (y : codingField p k) :
    (fun x => extension p k x y) ∈
      polynomialMaps (codingField p k) (Coefficient p k) (interpolationDegree p k) := by
  simp_rw [extension_comm]
  refine sum_fun_mem _ _ fun β _ => ?_
  refine Submodule.smul_mem _ (lagrangeBasis (interpolationNodes p k) β y) ?_
  refine sum_fun_mem _ _ fun α hα => ?_
  have := smul_mem (lagrangeBasis_mem hα (card_interpolationNodes hk))
    (const_mem (F := codingField p k) 0 (cornerValue p k α β))
  rwa [Nat.add_zero] at this

theorem extension_row (hk : 2 ≤ k) {i : Fin (fieldOrder p k)} (hi : i.val < earlyCount p k)
    (y : codingField p k) : extension p k (label p k i) y = rowFunction p k i y := by
  have hx := label_mem_interpolationNodes (p := p) (k := k) (t := i) (by omega)
  unfold extension
  rw [sum_lagrangeBasis_smul_of_mem hx
    (fun α => ∑ β ∈ interpolationNodes p k,
      lagrangeBasis (interpolationNodes p k) β y • cornerValue p k α β)]
  have hc : ∀ β, cornerValue p k (label p k i) β = rowFunction p k i β := fun β => by
    unfold cornerValue
    rw [Equiv.symm_apply_apply, ite_eq_left hi]
  simp_rw [hc]
  exact (eq_sum_lagrangeBasis (card_interpolationNodes hk) (rowFunction_mem hk hi) y).symm

theorem extension_column (hk : 2 ≤ k) {j : Fin (fieldOrder p k)} (hj : j.val < earlyCount p k)
    (x : codingField p k) : extension p k x (label p k j) = columnFunction p k j x := by
  have hy := label_mem_interpolationNodes (p := p) (k := k) (t := j) (by omega)
  rw [extension_comm, sum_lagrangeBasis_smul_of_mem hy
    (fun β => ∑ α ∈ interpolationNodes p k,
      lagrangeBasis (interpolationNodes p k) α x • cornerValue p k α β)]
  have hc : ∀ α, cornerValue p k α (label p k j) = columnFunction p k j α := fun α => by
    unfold cornerValue
    rw [Equiv.symm_apply_apply, ite_eq_left hj]
    split_ifs with h
    · rw [rowFunction_eq_columnFunction hk h hj, Equiv.apply_symm_apply]
    · rfl
  simp_rw [hc]
  exact (eq_sum_lagrangeBasis (card_interpolationNodes hk) (columnFunction_mem hk hj) x).symm

theorem extension_corner {a b : Fin (fieldOrder p k)}
    (ha : earlyCount p k ≤ a.val) (ha' : a.val < earlyCount p k + degreeBound p k)
    (hb : earlyCount p k ≤ b.val) (hb' : b.val < earlyCount p k + degreeBound p k) :
    extension p k (label p k a) (label p k b) = 0 := by
  unfold extension
  rw [sum_lagrangeBasis_smul_of_mem (label_mem_interpolationNodes ha')
    (fun α => ∑ β ∈ interpolationNodes p k,
      lagrangeBasis (interpolationNodes p k) β (label p k b) • cornerValue p k α β),
    sum_lagrangeBasis_smul_of_mem (label_mem_interpolationNodes hb')
      (fun β => cornerValue p k (label p k a) β)]
  unfold cornerValue
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_right (by omega),
    ite_eq_right (by omega)]

end

end Construction

end B0126.LogRatio
