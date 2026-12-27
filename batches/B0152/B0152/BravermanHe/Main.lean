module

public import B0152.BravermanHe.Flow
public import B0152.Network.Routing
public import B0152.Statements.Main

@[expose] public section

namespace B0152.BravermanHe

open B0073 B0073.BravermanHe Finset
open scoped ENNReal

universe u

noncomputable def sessionPaths (s : network.S) : List (List network.E) :=
  pathTable.flatMap fun x =>
    if x.session = s.val.val then List.replicate x.weight (x.edges.map toEdge) else []

theorem length_sessionPaths (s : network.S) :
    (sessionPaths s).length = 147 * denominator := by
  rw [sessionPaths, List.length_flatMap, ← sessionSum_eq (mem_sessionList s), sessionSum]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  split_ifs <;> simp

theorem isEdgeWalk_of_mem_sessionPaths {s : network.S} {p : List network.E}
    (h : p ∈ sessionPaths s) : IsEdgeWalk network (network.src s) p (network.snk s) := by
  rw [sessionPaths, List.mem_flatMap] at h
  obtain ⟨x, hx, hp⟩ := h
  split_ifs at hp with hs
  · rw [(List.mem_replicate.1 hp).2]
    exact (entry_spec hx).2.2 s hs
  · simp at hp

noncomputable def messagePath (j : network.S × Fin (147 * denominator)) : List network.E :=
  (sessionPaths j.1).getD j.2 []

theorem isEdgeWalk_messagePath (j : network.S × Fin (147 * denominator)) :
    IsEdgeWalk network (network.src j.1) (messagePath j) (network.snk j.1) := by
  have hj : j.2.val < (sessionPaths j.1).length := by
    rw [length_sessionPaths]
    exact j.2.isLt
  refine isEdgeWalk_of_mem_sessionPaths ?_
  rw [messagePath, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

theorem sum_fin_getD {α : Type*} (l : List α) {m : ℕ} (hm : l.length = m) (f : α → ℕ) (d : α) :
    ∑ k : Fin m, f (l.getD k d) = (l.map f).sum := by
  subst hm
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]

theorem sum_map_flatMap_replicate (L : List WeightedPath) (c : WeightedPath → Prop)
    [DecidablePred c] (g : WeightedPath → List network.E) (f : List network.E → ℕ) :
    ((L.flatMap fun x => if c x then List.replicate x.weight (g x) else []).map f).sum =
      (L.map fun x => if c x then x.weight * f (g x) else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    split_ifs <;> simp [List.map_replicate, List.sum_replicate]

theorem sum_sessions_ite (L : List WeightedPath) (hL : ∀ x ∈ L, x.session ∈ sessionList)
    (h : WeightedPath → ℕ) :
    ∑ s : network.S, (L.map fun x => if x.session = s.val.val then h x else 0).sum =
      (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih fun y hy => hL y (List.mem_cons_of_mem _ hy), add_left_inj]
    simp_rw [eq_toSession_iff (hL x List.mem_cons_self)]
    simp

theorem achievesRate (F : Type*) [Field F] :
    network.AchievesRate F (147 * denominator) (157 * denominator) := by
  refine ⟨routingCode network Prod.fst messagePath Finset.univ.toList,
    isLinearCode_routingCode Prod.fst messagePath isEdgeWalk_messagePath _
      fun j => Finset.mem_toList.2 (Finset.mem_univ j), fun e => ?_⟩
  rw [load_routingCode, Finset.sum_map_toList, Fintype.sum_prod_type]
  simp_rw [messagePath]
  have h1 : ∀ s : network.S, ∑ k : Fin (147 * denominator),
      (((sessionPaths s).getD k []).countP fun f => f = e) =
      (pathTable.map fun x => if x.session = s.val.val then
        x.weight * (x.edges.countP fun r => r == e.val.val) else 0).sum := by
    intro s
    rw [sum_fin_getD _ (length_sessionPaths s), sessionPaths, sum_map_flatMap_replicate]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [countP_map_toEdge (entry_spec hx).2.1]
  simp_rw [h1]
  rw [sum_sessions_ite pathTable fun x hx => (entry_spec hx).1, show network.cap e = 1 from rfl,
    one_mul]
  exact (edgeSum_eq e.val.isLt e.property).le

theorem ofReal_rate : (147 / 157 : ℝ≥0∞) = ENNReal.ofReal (147 / 157) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

theorem fractionalFlowRate_eq : network.fractionalFlowRate = 147 / 157 := by
  unfold Network.fractionalFlowRate
  rw [ofReal_rate]
  refine le_antisymm (iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ?_) ?_
  · exact ENNReal.ofReal_le_ofReal (flowRate_le hf)
  · exact le_iSup_of_le (147 / 157 : ℝ) (le_iSup_of_le (by norm_num)
      (le_iSup_of_le ⟨certificateFlow, isMulticommodityFlow_certificateFlow⟩ le_rfl))

theorem linearCodingCapacity_eq (K : Type u) [Field K] [CharZero K] :
    network.linearCodingCapacity K = 147 / 157 := by
  refine le_antisymm (capacity_le K) ?_
  have hD0 : (denominator : ℝ≥0∞) ≠ 0 := by exact_mod_cast denominator_pos.ne'
  unfold Network.linearCodingCapacity
  refine le_iSup_of_le (147 * denominator) (le_iSup_of_le (157 * denominator)
    (le_iSup_of_le (Nat.mul_pos (by norm_num) denominator_pos)
      (le_iSup_of_le (achievesRate K) (le_of_eq ?_))))
  push_cast
  rw [ENNReal.mul_div_mul_right _ _ hD0 (ENNReal.natCast_ne_top _)]

theorem braverman_he_exact_capacity : Statements.BravermanHeExactCapacity.{u} :=
  ⟨fractionalFlowRate_eq, ⟨147 * denominator, 157 * denominator,
    Nat.mul_pos (by norm_num) denominator_pos, Nat.mul_pos (by norm_num) denominator_pos, by ring,
    fun F _ => achievesRate F⟩, fun K _ _ => linearCodingCapacity_eq K⟩

end B0152.BravermanHe
