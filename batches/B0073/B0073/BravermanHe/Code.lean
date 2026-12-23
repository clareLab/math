module

public import B0073.BravermanHe.Facts
public import B0073.BravermanHe.Values
public import B0073.BravermanHe.Field

@[expose] public section

namespace B0073.BravermanHe

def position (s : network.S) : ℕ :=
  sessionList.idxOf s.val.val

theorem mem_sessionList (s : network.S) : s.val.val ∈ sessionList :=
  (sessionList_spec _ s.val.isLt).1 s.2

theorem position_lt (s : network.S) : position s < 157 := by
  rw [← sessionList_length]
  exact List.idxOf_lt_length_of_mem (mem_sessionList s)

theorem getD_position (s : network.S) : sessionList.getD (position s) 0 = s.val.val := by
  have h : position s < sessionList.length := List.idxOf_lt_length_of_mem (mem_sessionList s)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_idxOf h

noncomputable def codingVector (q : ℕ) : network.S × Fin 1 → GaloisField 3 2 :=
  fun s => galoisElement (digit (codeTable.getD q []) (position s.1))

noncomputable def inputVector (i : ℕ) : network.S × Fin 1 → GaloisField 3 2 :=
  fun s => if i < 910 then codingVector i s else if s.1.val.val = i - 910 then 1 else 0

theorem galoisElement_foldr (ins : List (ℕ × ℕ)) (f : ℕ → ℕ) :
    galoisElement (ins.foldr (fun ic acc => add9 (mul9 ic.2 (f ic.1)) acc) 0) =
      (ins.map fun ic => galoisElement ic.2 * galoisElement (f ic.1)).sum := by
  induction ins with
  | nil => simp [galoisElement_zero]
  | cons ic ins ih => simp [galoisElement_add9, galoisElement_mul9, ih]

theorem galoisElement_inputDigit (i : ℕ) (s : network.S × Fin 1) :
    galoisElement (inputDigit i (position s.1)) = inputVector i s := by
  unfold inputDigit inputVector
  rw [getD_position]
  split_ifs <;> simp [codingVector, galoisElement_zero, galoisElement_one]

theorem galoisElement_targetDigit (q : ℕ) (hq : q < 910) (s : network.S × Fin 1) :
    galoisElement (targetDigit q (position s.1)) =
      ((certificate.getD q []).map fun ic => galoisElement ic.2 * inputVector ic.1 s).sum := by
  have h := valueCheck_all q hq
  unfold valueCheck at h
  rw [List.all_eq_true] at h
  have hp := h (position s.1) (List.mem_range.2 (position_lt s.1))
  rw [beq_iff_eq] at hp
  rw [hp, combination]
  refine (galoisElement_foldr _ (fun i => inputDigit i (position s.1))).trans ?_
  simp only [galoisElement_inputDigit]

theorem vector_eq_sum (q : ℕ) (hq : q < 910) (w : network.S × Fin 1 → GaloisField 3 2)
    (hw : ∀ s, galoisElement (targetDigit q (position s.1)) = w s) :
    w = ((certificate.getD q []).map fun ic => galoisElement ic.2 • inputVector ic.1).sum := by
  funext s
  rw [Pi.list_sum_apply, ← hw, galoisElement_targetDigit q hq, List.map_map]
  rfl

theorem isInputAt_of_mem {q : ℕ} (hq : q < 910) {ic : ℕ × ℕ} (h : ic ∈ certificate.getD q []) :
    isInputAt (senderOf q) ic.1 = true := by
  have := causalityCheck_all q hq
  simp only [causalityCheck, Bool.and_eq_true, List.all_eq_true] at this
  exact this.2 ic h

def edgeKey (e : network.E) : ℕ :=
  topologicalOrder.idxOf (endpoints e.val.val).1.val

noncomputable def edgeList : List network.E :=
  (Finset.univ : Finset network.E).toList.mergeSort fun a b => decide (edgeKey a ≤ edgeKey b)

theorem mem_edgeList (e : network.E) : e ∈ edgeList := by
  simp [edgeList]

theorem nodup_edgeList : edgeList.Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

theorem sorted_edgeList : edgeList.Pairwise fun a b => edgeKey a ≤ edgeKey b := by
  have := List.pairwise_mergeSort (le := fun a b : network.E => decide (edgeKey a ≤ edgeKey b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset network.E).toList
  exact this.imp fun h => by simpa using h

noncomputable def transmissionOf (e : network.E) :
    network.Transmission (GaloisField 3 2) (network.S × Fin 1) :=
  ⟨e, true, codingVector e.val.val⟩

noncomputable def code : List (network.Transmission (GaloisField 3 2) (network.S × Fin 1)) :=
  edgeList.map transmissionOf

theorem mem_code (e : network.E) : transmissionOf e ∈ code :=
  List.mem_map.2 ⟨e, mem_edgeList e, rfl⟩

theorem mem_prefix {l₁ l₂ : List (network.Transmission (GaloisField 3 2) (network.S × Fin 1))}
    {t : network.Transmission (GaloisField 3 2) (network.S × Fin 1)}
    (hC : code = l₁ ++ t :: l₂) {e' : network.E} (hk : edgeKey e' < edgeKey t.edge) :
    transmissionOf e' ∈ l₁ := by
  have hs : code.Pairwise fun a b => edgeKey a.edge ≤ edgeKey b.edge := by
    unfold code
    rw [List.pairwise_map]
    exact sorted_edgeList
  have hm := mem_code e'
  rw [hC] at hs hm
  rcases List.mem_append.1 hm with h | h
  · exact h
  · exfalso
    rw [List.pairwise_append] at hs
    have h2 := List.pairwise_cons.1 hs.2.1
    rcases List.mem_cons.1 h with h3 | h3
    · rw [← h3, show (transmissionOf e').edge = e' from rfl] at hk
      exact lt_irrefl _ hk
    · have h4 : edgeKey t.edge ≤ edgeKey (transmissionOf e').edge := h2.1 _ h3
      rw [show (transmissionOf e').edge = e' from rfl] at h4
      exact absurd hk (not_lt.2 h4)

def sessionOf (x : ℕ) (h : x ∈ sessionList) : network.S :=
  ⟨⟨x, sessionList_lt x h⟩, (sessionList_spec x (sessionList_lt x h)).2 h⟩

theorem inputVector_session {i : ℕ} (hi : ¬ i < 910) (h : i - 910 ∈ sessionList) :
    inputVector i = Pi.single (sessionOf (i - 910) h, 0) 1 := by
  funext ⟨s, k⟩
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  by_cases hs : s.val.val = i - 910
  · have : s = sessionOf (i - 910) h := Subtype.ext (Fin.ext hs)
    simp [inputVector, hi, this, sessionOf]
  · have : s ≠ sessionOf (i - 910) h := fun h' => hs (by rw [h']; rfl)
    simp [inputVector, hi, hs, this]

theorem inputVector_edge {i : ℕ} (hi : i < 910) : inputVector i = codingVector i := by
  funext s
  simp [inputVector, hi]

theorem session_mem_knowledge
    (l : List (network.Transmission (GaloisField 3 2) (network.S × Fin 1)))
    {x : ℕ} (h : x ∈ sessionList) {v : network.V}
    (hv : (endpointsOf incidenceTable x).1.val = v.val) :
    Pi.single (sessionOf x h, (0 : Fin 1)) (1 : GaloisField 3 2) ∈
      network.knowledge Prod.fst l v := by
  refine Submodule.subset_span (Or.inl ⟨(sessionOf x h, 0), ?_, rfl⟩)
  show (endpoints x).1 = v
  rw [endpoints_eq]
  exact Fin.ext hv

theorem edge_mem_knowledge {l : List (network.Transmission (GaloisField 3 2) (network.S × Fin 1))}
    (e' : network.E) (hmem : transmissionOf e' ∈ l) {v : network.V}
    (hv : (endpoints e'.val.val).2 = v) :
    codingVector e'.val.val ∈ network.knowledge Prod.fst l v :=
  Submodule.subset_span (Or.inr ⟨transmissionOf e', hmem, hv, rfl⟩)

theorem input_mem_knowledge {q : ℕ} (hq : q < 910) {ic : ℕ × ℕ}
    (hic : ic ∈ certificate.getD q [])
    (l : List (network.Transmission (GaloisField 3 2) (network.S × Fin 1))) {v : network.V}
    (hv : senderOf q = v.val)
    (hl : ∀ e' : network.E, (endpoints e'.val.val).2 = v → transmissionOf e' ∈ l) :
    inputVector ic.1 ∈ network.knowledge Prod.fst l v := by
  have hok := isInputAt_of_mem hq hic
  rw [hv] at hok
  by_cases hi : ic.1 < 910
  · simp only [isInputAt, hi, ite_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    have hnd : ic.1 ∉ deleted := by simpa using hok.1
    let e' : network.E := ⟨⟨ic.1, hi⟩, hnd⟩
    have hve : (endpoints e'.val.val).2 = v := by
      rw [endpoints_eq]
      exact Fin.ext hok.2
    rw [inputVector_edge hi]
    exact edge_mem_knowledge e' (hl e' hve) hve
  · simp only [isInputAt, hi, ite_false, Bool.and_eq_true, beq_iff_eq] at hok
    have hm : ic.1 - 910 ∈ sessionList := by simpa using hok.1
    rw [inputVector_session hi hm]
    exact session_mem_knowledge l hm hok.2

theorem isLinearCode_code : network.IsLinearCode Prod.fst code := by
  refine ⟨fun l₁ t l₂ hC => ?_, fun j => ?_⟩
  · have ht : t ∈ code := hC ▸ List.mem_append_right l₁ List.mem_cons_self
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
    have hq : e.val.val < 910 := e.val.isLt
    have hnd : e.val.val ∉ deleted := e.2
    have hid := vector_eq_sum e.val.val hq (codingVector e.val.val)
      (fun s => by simp [targetDigit, hnd, codingVector])
    show codingVector e.val.val ∈ network.knowledge Prod.fst l₁ (endpoints e.val.val).1
    rw [hid]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨ic, hic, rfl⟩ := List.mem_map.1 hx
    refine Submodule.smul_mem _ _ (input_mem_knowledge hq hic l₁ ?_ fun e' he' => ?_)
    · simp [senderOf, hnd, endpoints_eq]
    · refine mem_prefix hC ?_
      show topologicalOrder.idxOf (endpoints e'.val.val).1.val <
        topologicalOrder.idxOf (endpoints e.val.val).1.val
      rw [← he']
      exact endpoints_order _ e'.val.isLt
  · obtain ⟨s, k⟩ := j
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have hq : s.val.val < 910 := s.val.isLt
    have hd : s.val.val ∈ deleted := s.2.1
    have hid := vector_eq_sum s.val.val hq (Pi.single (s, 0) 1) (fun s' => by
      obtain ⟨s', k'⟩ := s'
      have hk' : k' = 0 := Subsingleton.elim _ _
      subst hk'
      simp only [targetDigit, hd, ite_true, getD_position]
      by_cases hs : s'.val.val = s.val.val
      · have : s' = s := Subtype.ext (Fin.ext hs)
        simp [this, galoisElement_one]
      · have : s' ≠ s := fun h' => hs (by rw [h'])
        simp [hs, this, galoisElement_zero])
    show Pi.single (s, 0) 1 ∈ network.knowledge Prod.fst code (endpoints s.val.val).2
    rw [hid]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨ic, hic, rfl⟩ := List.mem_map.1 hx
    refine Submodule.smul_mem _ _ (input_mem_knowledge hq hic code ?_ fun e' _ => mem_code e')
    simp [senderOf, hd, endpoints_eq]

theorem load_code (e : network.E) : network.load code e ≤ network.cap e * 1 := by
  have h1 := List.count_eq_one_of_mem nodup_edgeList (mem_edgeList e)
  have h2 : network.load code e = edgeList.count e := by
    simp only [Network.load, code, List.countP_map, List.count]
    congr 1
  rw [h2, h1]
  rfl

theorem achievesRate : network.AchievesRate (GaloisField 3 2) 1 1 :=
  ⟨code, isLinearCode_code, load_code⟩

end B0073.BravermanHe
