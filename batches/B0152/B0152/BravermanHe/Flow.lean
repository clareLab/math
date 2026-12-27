module

public import B0073.BravermanHe.Main
public import B0073.Code.Duality
public import B0073.Graph.Potential
public import B0073.Routing.Duality
public import B0152.BravermanHe.Paths

@[expose] public section

namespace B0152.BravermanHe

open B0073 B0073.BravermanHe Finset

theorem denominator_pos : 0 < denominator := by
  unfold denominator
  positivity

def pathEdges (i : Fin pathTable.length) : List network.E :=
  pathTable[i.1].edges.map toEdge

noncomputable def pathCoefficient (s : network.S) (i : Fin pathTable.length) : ℝ :=
  if pathTable[i.1].session = s.val.val then (pathTable[i.1].weight : ℝ) / (157 * denominator)
  else 0

noncomputable def certificateFlow (s : network.S) : network.E → Bool → ℝ :=
  fun e b => ∑ i, pathCoefficient s i *
    walkFlow network (orient network (network.src s) (pathEdges i)) e b

theorem pathCoefficient_nonneg (s : network.S) (i : Fin pathTable.length) :
    0 ≤ pathCoefficient s i := by
  unfold pathCoefficient
  split_ifs
  · positivity
  · exact le_rfl

theorem cast_sum_pathTable (f : WeightedPath → ℕ) :
    (((pathTable.map f).sum : ℕ) : ℝ) = ∑ i : Fin pathTable.length, (f pathTable[i.1] : ℝ) := by
  rw [← Fin.sum_univ_fun_getElem]
  push_cast
  rfl

theorem sum_pathCoefficient (s : network.S) :
    ∑ i, pathCoefficient s i = 147 / 157 := by
  have h := sessionSum_eq (mem_sessionList s)
  have hc : ((sessionSum s.val.val : ℕ) : ℝ) = 147 * denominator := by
    rw [h]
    push_cast
    ring
  simp only [sessionSum, cast_sum_pathTable] at hc
  have hD : (0 : ℝ) < denominator := by exact_mod_cast denominator_pos
  unfold pathCoefficient
  have : ∀ i : Fin pathTable.length,
      (if pathTable[i.1].session = s.val.val then (pathTable[i.1].weight : ℝ) / (157 * denominator)
        else 0) =
      ((if pathTable[i.1].session = s.val.val then pathTable[i.1].weight else 0 : ℕ) : ℝ) /
        (157 * denominator) := by
    intro i
    split_ifs <;> simp
  simp_rw [this]
  rw [← Finset.sum_div, hc]
  exact mul_div_mul_right _ _ hD.ne'

theorem sum_pathCoefficient_sessions (i : Fin pathTable.length) :
    ∑ s, pathCoefficient s i = (pathTable[i.1].weight : ℝ) / (157 * denominator) := by
  have hmem := (entry_spec (List.getElem_mem i.isLt)).1
  unfold pathCoefficient
  simp_rw [eq_toSession_iff hmem]
  simp

theorem netOutflow_certificateFlow (s : network.S) (v : network.V) :
    network.netOutflow (certificateFlow s) v =
      (if v = network.src s then 147 / 157 else 0) -
        (if v = network.snk s then 147 / 157 else 0) := by
  unfold certificateFlow
  rw [netOutflow_sum]
  have : ∀ i : Fin pathTable.length, pathCoefficient s i *
      network.netOutflow (walkFlow network (orient network (network.src s) (pathEdges i))) v =
      pathCoefficient s i * ((if v = network.src s then 1 else 0) -
        (if v = network.snk s then 1 else 0)) := by
    intro i
    by_cases hs : pathTable[i.1].session = s.val.val
    · rw [pathEdges, netOutflow_walkFlow network ((entry_spec (List.getElem_mem i.isLt)).2.2 s hs)]
    · simp [pathCoefficient, hs]
  simp_rw [this]
  rw [← Finset.sum_mul, sum_pathCoefficient]
  split_ifs <;> ring

theorem sum_certificateFlow (e : network.E) :
    ∑ s, (certificateFlow s e true + certificateFlow s e false) = 1 := by
  have hvalid := fun i : Fin pathTable.length => entry_spec (List.getElem_mem i.isLt)
  have h1 : ∀ s, certificateFlow s e true + certificateFlow s e false =
      ∑ i, pathCoefficient s i *
        ((pathTable[i.1].edges.countP fun r => r == e.val.val : ℕ) : ℝ) := by
    intro s
    unfold certificateFlow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, walkFlow_orient_add, pathEdges, countP_map_toEdge (hvalid i).2.1]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_pathCoefficient_sessions]
  have he := edgeSum_eq e.val.isLt e.property
  have hc : ((edgeSum e.val.val : ℕ) : ℝ) = 157 * denominator := by
    rw [he]
    push_cast
    ring
  simp only [edgeSum, cast_sum_pathTable] at hc
  have hD : (0 : ℝ) < denominator := by exact_mod_cast denominator_pos
  have : ∀ i : Fin pathTable.length,
      (pathTable[i.1].weight : ℝ) / (157 * denominator) *
        ((pathTable[i.1].edges.countP fun r => r == e.val.val : ℕ) : ℝ) =
      ((pathTable[i.1].weight * pathTable[i.1].edges.countP fun r => r == e.val.val : ℕ) : ℝ) /
        (157 * denominator) := by
    intro i
    push_cast
    ring
  simp_rw [this]
  rw [← Finset.sum_div, hc]
  exact div_self (by positivity)

theorem isMulticommodityFlow_certificateFlow :
    network.IsMulticommodityFlow (147 / 157) certificateFlow := by
  refine ⟨fun s e b => ?_, fun e => ?_, fun s v => netOutflow_certificateFlow s v⟩
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (pathCoefficient_nonneg s i) (walkFlow_nonneg network _ e b)
  · rw [sum_certificateFlow, show network.cap e = 1 from rfl, Nat.cast_one]

theorem flowRate_le {r : ℝ} {f : network.S → network.E → Bool → ℝ}
    (hf : network.IsMulticommodityFlow r f) : r ≤ 147 / 157 := by
  have hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → network.E ⊕ network.S)
      (v : Fin (n + 1) → network.V), IsCycle network.augmentedEnds c v →
        ∀ i, (fun _ => (6 : ℝ)) (c i) ≤ ∑ k, (fun _ => (1 : ℝ)) (c k) := by
    intro n c v hc _
    have := cycle_length_ge_six n c v hc
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have hpot : ∀ s : network.S, ∃ π : network.V → ℝ,
      π (network.src s) - π (network.snk s) = 5 ∧
        ∀ e : network.E, |π (network.ends e).2 - π (network.ends e).1| ≤ 1 := by
    intro s
    obtain ⟨π, h1, h2⟩ := exists_potential (ends := network.augmentedEnds)
      (l := fun _ => (1 : ℝ)) (γ := fun _ => (6 : ℝ)) (fun _ => one_pos) hcyc (.inr s)
      (by norm_num)
    refine ⟨π, ?_, fun e => h2 (.inl e) (by simp)⟩
    simp only [Network.augmentedEnds] at h1
    linarith
  choose π hπ1 hπ2 using hpot
  have h : r * ∑ s, (-π s (network.snk s) - -π s (network.src s)) ≤
      ∑ e : network.E, (1 : ℝ) * network.cap e :=
    network.flow_weak_duality_of_nonneg hf (fun _ => 1) (fun _ => zero_le_one)
      (fun s v => -π s v) (fun s e => by simpa only [neg_sub_neg] using hπ2 s e)
  have hl : ∑ s, (-π s (network.snk s) - -π s (network.src s)) = 157 * 5 := by
    rw [show (157 * 5 : ℝ) = ∑ _s : network.S, (5 : ℝ) by
      rw [Finset.sum_const, Finset.card_univ, card_sessions]
      norm_num]
    refine Finset.sum_congr rfl fun s _ => ?_
    linarith [hπ1 s]
  have hcap : ∀ e : network.E, network.cap e = 1 := fun _ => rfl
  have hr : ∑ e : network.E, (1 : ℝ) * network.cap e = 735 := by
    simp only [hcap, Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ, card_edges]
    norm_num
  rw [hl, hr] at h
  linarith

end B0152.BravermanHe
