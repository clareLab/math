module

public import B0079.Biaffine.Extension
public import B0079.Biaffine.Pairing
public import B0079.Biaffine.Network

@[expose] public section

namespace B0079

noncomputable section

variable (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℕ) (lab : Fin (s * s) ≃ K)

abbrev Message := Session K s × Fin 1 → K

abbrev CellVector := Fin s × Fin s → Message K s

def segment (m len : ℕ) : Finset (Fin (s * s)) :=
  Finset.univ.filter fun b => m ≤ b.val ∧ b.val < m + len

omit [Field K] [Fintype K] [DecidableEq K] in
theorem mem_segment {m len : ℕ} {b : Fin (s * s)} :
    b ∈ segment s m len ↔ m ≤ b.val ∧ b.val < m + len := by
  simp [segment]

theorem card_segment_le (m len : ℕ) : (segment s m len).card ≤ len := by
  rw [← Finset.card_map Fin.valEmbedding]
  calc _ ≤ (Finset.Ico m (m + len)).card := Finset.card_le_card fun n hn => by
          simp only [Finset.mem_map, mem_segment, Fin.valEmbedding_apply] at hn
          obtain ⟨a, ha, rfl⟩ := hn
          simpa using ha
    _ = len := by simp

theorem card_segment (m len : ℕ) (h : m + len ≤ s * s) : (segment s m len).card = len := by
  refine le_antisymm (card_segment_le s m len) ?_
  rw [← Finset.card_map Fin.valEmbedding]
  calc len = (Finset.Ico m (m + len)).card := by simp
    _ ≤ _ := Finset.card_le_card fun n hn => by
          simp only [Finset.mem_Ico] at hn
          simp only [Finset.mem_map, mem_segment, Fin.valEmbedding_apply]
          exact ⟨⟨n, by omega⟩, ⟨hn.1, hn.2⟩, rfl⟩

def edgeValue (C : CellVector K s) (w z : K) : Message K s :=
  ∑ ab : Fin s × Fin s, (w ^ (s * (ab.1 : ℕ)) * z ^ (ab.2 : ℕ)) • C ab

omit [Fintype K] [DecidableEq K] in
theorem edgeValue_left (C : CellVector K s) (γ w : K) :
    edgeValue K s C w (γ - w) = cellValues s γ C w := rfl

omit [DecidableEq K] in
theorem edgeValue_right (hK : IsFrobeniusSquare K s) (C : CellVector K s) (x y z : K) :
    edgeValue K s C (x ^ s * y - z) z =
      cellValues s (x * y ^ s) (fun ab => C (ab.2, ab.1)) (z ^ s) := by
  unfold edgeValue cellValues
  rw [← (Equiv.prodComm (Fin s) (Fin s)).sum_comp]
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, pairV]
  congr 1
  rw [pow_mul, hK.mul_sub_pow, pow_mul, hK.pow_pow, mul_comm]

omit [Fintype K] [DecidableEq K] in
theorem incidenceSum_false (i j : Fin (s * s)) :
    incidenceSum K s lab false i j = lab i ^ s * lab j := by
  simp [incidenceSum, incidenceLabel]

omit [Fintype K] [DecidableEq K] in
theorem incidenceSum_true (i j : Fin (s * s)) :
    incidenceSum K s lab true i j = lab i * lab j ^ s := by
  simp [incidenceSum, incidenceLabel]

def relay (lo : ℕ) (nodes : Fin (s * s) → Finset (Fin (s * s)))
    (base : Bool → Fin (s * s) → K → Fin (s * s) → Message K s)
    (side : Bool) (a : Fin (s * s)) (c : K) : K → Message K s :=
  interp (nodes a) lab fun b =>
    if _h : lo ≤ b.val ∧ b.val < a.val then
      relay lo nodes base (!side) b (incidenceSum K s lab side a b - c) (lab a)
    else base side a c b
termination_by a.val
decreasing_by exact _h.2

omit [Fintype K] [DecidableEq K] in
theorem relay_eq (lo : ℕ) (nodes : Fin (s * s) → Finset (Fin (s * s)))
    (base : Bool → Fin (s * s) → K → Fin (s * s) → Message K s)
    (side : Bool) (a : Fin (s * s)) (c : K) :
    relay K s lab lo nodes base side a c = interp (nodes a) lab fun b =>
      if _h : lo ≤ b.val ∧ b.val < a.val then
        relay K s lab lo nodes base (!side) b (incidenceSum K s lab side a b - c) (lab a)
      else base side a c b := by
  rw [relay]

omit [Fintype K] [DecidableEq K] in
theorem relay_node (lo : ℕ) (nodes : Fin (s * s) → Finset (Fin (s * s)))
    (base : Bool → Fin (s * s) → K → Fin (s * s) → Message K s)
    (side : Bool) (a : Fin (s * s)) (c : K) {b : Fin (s * s)} (hb : b ∈ nodes a)
    (h : lo ≤ b.val ∧ b.val < a.val) :
    relay K s lab lo nodes base side a c (lab b) =
      relay K s lab lo nodes base (!side) b (incidenceSum K s lab side a b - c) (lab a) := by
  rw [relay_eq, interp_node lab.injective.injOn _ hb]
  split_ifs
  rfl

omit [Fintype K] [DecidableEq K] in
theorem relay_node_base (lo : ℕ) (nodes : Fin (s * s) → Finset (Fin (s * s)))
    (base : Bool → Fin (s * s) → K → Fin (s * s) → Message K s)
    (side : Bool) (a : Fin (s * s)) (c : K) {b : Fin (s * s)} (hb : b ∈ nodes a)
    (h : ¬ (lo ≤ b.val ∧ b.val < a.val)) :
    relay K s lab lo nodes base side a c (lab b) = base side a c b := by
  rw [relay_eq, interp_node lab.injective.injOn _ hb]
  split_ifs
  rfl

omit [Fintype K] [DecidableEq K] in
theorem relay_mem_polyLE (lo : ℕ) (nodes : Fin (s * s) → Finset (Fin (s * s)))
    (base : Bool → Fin (s * s) → K → Fin (s * s) → Message K s)
    (side : Bool) (a : Fin (s * s)) (c : K) :
    relay K s lab lo nodes base side a c ∈ polyLE K (Message K s) ((nodes a).card - 1) := by
  rw [relay_eq]
  exact interp_mem_polyLE lab.injective.injOn _

variable (hs : 2 ≤ s)

def nodesLow (a : Fin (s * s)) : Finset (Fin (s * s)) :=
  segment s 0 (a.val + 1) ∪ segment s (s * s + 1 + a.val - blockSize s) (blockSize s - 1 - a.val)

def lowSession (side : Bool) (a : Fin (s * s)) (c : K) (b : Fin (s * s))
    (h : a.val < blockSize s ∧ IsDemandCell s a b) : Session K s :=
  (side, ⟨⟨a.val, h.1⟩, ⟨s * s - 1 - b.val, by
    show s * s - 1 - b.val < blockSize s - 1 - a.val
    have := blockSize_lt s hs
    have := b.2
    have := h.1
    rcases h.2 with h2 | h2 <;> omega⟩⟩, c)

def baseLow (side : Bool) (a : Fin (s * s)) (c : K) (b : Fin (s * s)) : Message K s :=
  if h : a.val < blockSize s ∧ IsDemandCell s a b then
    Pi.single (lowSession K s hs side a c b h, 0) 1
  else 0

def relayLow : Bool → Fin (s * s) → K → K → Message K s :=
  relay K s lab 0 (nodesLow s) (baseLow K s hs)

include hs in
omit [Field K] [Fintype K] [DecidableEq K] in
theorem mem_nodesLow {a b : Fin (s * s)} (ha : a.val < blockSize s) :
    b ∈ nodesLow s a ↔ b.val ≤ a.val ∨ IsDemandCell s a b := by
  have := blockSize_lt s hs
  have := b.2
  simp only [nodesLow, Finset.mem_union, mem_segment, IsDemandCell]
  omega

omit [Field K] [Fintype K] [DecidableEq K] in
theorem card_nodesLow {a : Fin (s * s)} (ha : a.val < blockSize s) :
    (nodesLow s a).card ≤ blockSize s := by
  have h1 := Finset.card_union_le (segment s 0 (a.val + 1))
    (segment s (s * s + 1 + a.val - blockSize s) (blockSize s - 1 - a.val))
  have h2 := card_segment_le s 0 (a.val + 1)
  have h3 := card_segment_le s (s * s + 1 + a.val - blockSize s) (blockSize s - 1 - a.val)
  unfold nodesLow
  omega

omit [Fintype K] in
theorem relayLow_mem_polyLE (side : Bool) {a : Fin (s * s)} (ha : a.val < blockSize s)
    (c : K) : relayLow K s lab hs side a c ∈ polyLE K (Message K s) (blockSize s - 1) :=
  polyLE_mono (by have := card_nodesLow s ha; omega) (relay_mem_polyLE K s lab _ _ _ side a c)

include hs in
theorem not_isDemandCell_self (a : Fin (s * s)) : ¬ IsDemandCell s a a := by
  have := blockSize_lt s hs
  unfold IsDemandCell
  omega

omit [Fintype K] in
theorem relayLow_self (side : Bool) {a : Fin (s * s)} (ha : a.val < blockSize s) (c : K) :
    relayLow K s lab hs side a c (lab a) = 0 := by
  unfold relayLow
  rw [relay_node_base K s lab _ _ _ side a c ((mem_nodesLow s hs ha).mpr (Or.inl le_rfl))
    (by omega)]
  simp [baseLow, not_isDemandCell_self s hs a]

omit [Fintype K] in
theorem relayLow_symm (side : Bool) {a b : Fin (s * s)} (ha : a.val < blockSize s)
    (hb : b.val < blockSize s) (c : K) :
    relayLow K s lab hs side a c (lab b) =
      relayLow K s lab hs (!side) b (incidenceSum K s lab side a b - c) (lab a) := by
  rcases lt_trichotomy b.val a.val with h | h | h
  · unfold relayLow
    rw [relay_node K s lab _ _ _ side a c ((mem_nodesLow s hs ha).mpr (Or.inl h.le))
      ⟨Nat.zero_le _, h⟩]
  · have hab : a = b := Fin.ext h.symm
    subst hab
    rw [relayLow_self K s lab hs side ha, relayLow_self K s lab hs (!side) ha]
  · unfold relayLow
    rw [relay_node K s lab _ _ _ (!side) b _ ((mem_nodesLow s hs hb).mpr (Or.inl h.le))
      ⟨Nat.zero_le _, h⟩, Bool.not_not, incidenceSum_comm, sub_sub_cancel]

def cellLowRow (a : Fin (s * s)) (y : K) : CellVector K s :=
  cellCoords s (lab a ^ s * y) fun w => relayLow K s lab hs false a w y

def cellLowColumn (b : Fin (s * s)) (x : K) : CellVector K s :=
  fun ab => cellCoords s (lab b ^ s * x) (fun ζ => relayLow K s lab hs true b (ζ ^ s) x)
    (ab.2, ab.1)

theorem cellLowRow_mem_polyLE {a : Fin (s * s)} (ha : a.val < blockSize s) :
    cellLowRow K s lab hs a ∈ polyLE K (CellVector K s) ((s - 1) + (blockSize s - 1)) := by
  refine pi_mem_polyLE fun ab => sum_mem_polyLE _ fun w _ => ?_
  exact smul_mem_polyLE (pairW_mem_polyLE _ ab w) (relayLow_mem_polyLE K s lab hs false ha w)

theorem cellLowColumn_mem_polyLE {b : Fin (s * s)} (hb : b.val < blockSize s) :
    cellLowColumn K s lab hs b ∈ polyLE K (CellVector K s) ((s - 1) + (blockSize s - 1)) := by
  refine pi_mem_polyLE fun ab => sum_mem_polyLE _ fun ζ _ => ?_
  exact smul_mem_polyLE (pairW_mem_polyLE _ _ ζ)
    (relayLow_mem_polyLE K s lab hs true hb (ζ ^ s))

theorem cellValues_cellLowColumn (hK : IsFrobeniusSquare K s) (b : Fin (s * s)) (x z : K) :
    edgeValue K s (cellLowColumn K s lab hs b x) (x ^ s * lab b - z) z =
      relayLow K s lab hs true b z x := by
  rw [edgeValue_right K s hK]
  have : (fun ab : Fin s × Fin s => cellLowColumn K s lab hs b x (ab.2, ab.1)) =
      cellCoords s (x * lab b ^ s) (fun ζ => relayLow K s lab hs true b (ζ ^ s) x) := by
    ext ab
    simp [cellLowColumn, mul_comm]
  rw [this, cellValues_cellCoords hK, hK.pow_pow]

theorem cellLow_consistent (hK : IsFrobeniusSquare K s) {a b : Fin (s * s)}
    (ha : a.val < blockSize s) (hb : b.val < blockSize s) :
    cellLowRow K s lab hs a (lab b) = cellLowColumn K s lab hs b (lab a) := by
  apply cellValues_injective hK (lab a ^ s * lab b)
  rw [cellLowRow, cellValues_cellCoords hK]
  funext w
  have key := cellValues_cellLowColumn K s lab hs hK b (lab a) (lab a ^ s * lab b - w)
  rw [show lab a ^ s * lab b - (lab a ^ s * lab b - w) = w by ring, edgeValue_left] at key
  rw [key, relayLow_symm K s lab hs false ha hb, incidenceSum_false]
  rfl

def segLow : Finset (Fin (s * s)) := segment s 0 (blockSize s)

def segSquare : Finset (Fin (s * s)) := segment s (blockSize s) (s - 1)

def segCentral : Finset (Fin (s * s)) := segment s 0 (blockSize s + (s - 1))

structure IsCellExtension (F : K → K → CellVector K s) : Prop where
  row : ∀ a : Fin (s * s), a.val < blockSize s → ∀ y, F (lab a) y = cellLowRow K s lab hs a y
  column : ∀ b : Fin (s * s), b.val < blockSize s → ∀ x,
    F x (lab b) = cellLowColumn K s lab hs b x
  square : ∀ a ∈ segSquare s, ∀ b ∈ segSquare s, F (lab a) (lab b) = 0
  poly_right : ∀ x, (fun y => F x y) ∈ polyLE K (CellVector K s) ((s - 1) + (blockSize s - 1))
  poly_left : ∀ y, (fun x => F x y) ∈ polyLE K (CellVector K s) ((s - 1) + (blockSize s - 1))

theorem exists_cellExtension (hK : IsFrobeniusSquare K s) : ∃ F, IsCellExtension K s lab hs F := by
  have hA := blockSize_lt s hs
  have hE : (segLow s).card = blockSize s := card_segment s _ _ (by omega)
  have hQ : (segSquare s).card = s - 1 := card_segment s _ _ (by omega)
  have hdisj : Disjoint (segLow s) (segSquare s) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    rw [segLow, mem_segment] at h1
    rw [segSquare, mem_segment] at h2
    omega
  have hmemE : ∀ a, a ∈ segLow s ↔ a.val < blockSize s := by
    intro a
    rw [segLow, mem_segment]
    omega
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := exists_extension (X := segLow s) (Y := segLow s)
    (X' := segSquare s) (Y' := segSquare s) lab.injective (T := (s - 1) + (blockSize s - 1))
    (by omega) (by omega) (by omega) (by omega) hdisj hdisj (cellLowRow K s lab hs)
    (cellLowColumn K s lab hs)
    (fun a ha => cellLowRow_mem_polyLE K s lab hs ((hmemE a).mp ha))
    (fun b hb => cellLowColumn_mem_polyLE K s lab hs ((hmemE b).mp hb))
    (fun a ha b hb => cellLow_consistent K s lab hs hK ((hmemE a).mp ha) ((hmemE b).mp hb))
  exact ⟨F, fun a ha y => h1 a ((hmemE a).mpr ha) y, fun b hb x => h2 b ((hmemE b).mpr hb) x,
    h3, h4, h5⟩

def lineValueLeft (F : K → K → CellVector K s) (a : Fin (s * s)) (w y : K) : Message K s :=
  edgeValue K s (F (lab a) y) w (lab a ^ s * y - w)

def lineValueRight (F : K → K → CellVector K s) (b : Fin (s * s)) (z x : K) : Message K s :=
  edgeValue K s (F x (lab b)) (x ^ s * lab b - z) z

def lineValue (F : K → K → CellVector K s) (side : Bool) (a : Fin (s * s)) (c : K) :
    K → Message K s :=
  if side then lineValueRight K s lab F a c else lineValueLeft K s lab F a c

omit [Fintype K] [DecidableEq K] in
theorem lineValue_symm (F : K → K → CellVector K s) (side : Bool) (a b : Fin (s * s)) (c : K) :
    lineValue K s lab F (!side) b (incidenceSum K s lab side a b - c) (lab a) =
      lineValue K s lab F side a c (lab b) := by
  cases side
  · simp only [lineValue, Bool.not_false, ↓reduceIte, lineValueRight, lineValueLeft,
      incidenceSum_false, Bool.false_eq_true, sub_sub_cancel]
  · simp only [lineValue, Bool.not_true, Bool.false_eq_true, lineValueLeft, lineValueRight,
      ↓reduceIte, incidenceSum_true]
    congr 1
    · rw [mul_comm]
    · ring

theorem relayLow_eq_lineValue (hK : IsFrobeniusSquare K s) {F : K → K → CellVector K s}
    (hF : IsCellExtension K s lab hs F) (side : Bool) {a : Fin (s * s)} (ha : a.val < blockSize s)
    (c : K) : relayLow K s lab hs side a c = lineValue K s lab F side a c := by
  ext y : 1
  cases side
  · show _ = edgeValue K s (F (lab a) y) c (lab a ^ s * y - c)
    rw [hF.row a ha, edgeValue_left, cellLowRow, cellValues_cellCoords hK]
  · show _ = edgeValue K s (F y (lab a)) (y ^ s * lab a - c) c
    rw [hF.column a ha, cellValues_cellLowColumn K s lab hs hK]

def hubColumn (i b : Fin (s * s)) : CellVector K s :=
  cellCoords s (incidenceSum K s lab false i b) fun w =>
    relayLow K s lab hs true b (incidenceSum K s lab false i b - w) (lab i)

def hubRow (a j : Fin (s * s)) : CellVector K s :=
  cellCoords s (incidenceSum K s lab false a j) fun w =>
    relayLow K s lab hs false a
      (incidenceSum K s lab true j a - (incidenceSum K s lab false a j - w)) (lab j)

def squareColumn (j : Fin (s * s)) : K → CellVector K s :=
  interp (segCentral s) lab fun a =>
    if a.val < blockSize s then hubRow K s lab hs a j else 0

def centralRow (i : Fin (s * s)) : K → CellVector K s :=
  interp (segCentral s) lab fun b =>
    if b.val < blockSize s then hubColumn K s lab hs i b
    else squareColumn K s lab hs b (lab i)

def centralColumn (j : Fin (s * s)) : K → CellVector K s :=
  interp (segCentral s) lab fun a =>
    if a.val < blockSize s then hubRow K s lab hs a j else centralRow K s lab hs a (lab j)

def central (side : Bool) (i : Fin (s * s)) (c : K) (j : Fin (s * s)) : Message K s :=
  if side then
    edgeValue K s (centralColumn K s lab hs i (lab j)) (incidenceSum K s lab false j i - c) c
  else edgeValue K s (centralRow K s lab hs i (lab j)) c (incidenceSum K s lab false i j - c)

def nodesHigh (a : Fin (s * s)) : Finset (Fin (s * s)) :=
  segment s (blockSize s + a.val - s * s) (s * s - blockSize s)

def baseHigh (side : Bool) (a : Fin (s * s)) (c : K) (b : Fin (s * s)) : Message K s :=
  if b.val < blockSize s then
    relayLow K s lab hs (!side) b (incidenceSum K s lab side a b - c) (lab a)
  else central K s lab hs (!side) b (incidenceSum K s lab side a b - c) a

def relayHigh : Bool → Fin (s * s) → K → K → Message K s :=
  relay K s lab (s * s - blockSize s) (nodesHigh s) (baseHigh K s lab hs)

include hs in
theorem one_le_blockSize : 1 ≤ blockSize s := by
  obtain ⟨r, hr, h1, h2⟩ := blockSize_spec s (by omega)
  have : 0 < (s - 1) * (s - 1) := Nat.mul_pos (by omega) (by omega)
  omega

include hs in
theorem card_segCentral : (segCentral s).card = blockSize s + (s - 1) := by
  have := blockSize_lt s hs
  exact card_segment s _ _ (by omega)

theorem mem_segCentral {a : Fin (s * s)} (ha : a ∈ segCentral s) :
    a.val < blockSize s ∨ a ∈ segSquare s := by
  rw [segCentral, mem_segment] at ha
  rw [segSquare, mem_segment]
  omega

include hs in
theorem degree_lt_card_segCentral :
    (s - 1) + (blockSize s - 1) < (segCentral s).card := by
  rw [card_segCentral s hs]
  have := one_le_blockSize s hs
  omega

section Truth

variable {K s lab hs} (hK : IsFrobeniusSquare K s) {F : K → K → CellVector K s}
  (hF : IsCellExtension K s lab hs F)
include hK hF

theorem hubColumn_eq {b : Fin (s * s)} (hb : b.val < blockSize s) (i : Fin (s * s)) :
    hubColumn K s lab hs i b = F (lab i) (lab b) := by
  rw [hubColumn, ← cellCoords_cellValues hK (incidenceSum K s lab false i b)
    (F (lab i) (lab b))]
  congr 1
  funext w
  rw [relayLow_eq_lineValue K s lab hs hK hF true hb]
  show edgeValue K s (F (lab i) (lab b)) (lab i ^ s * lab b - _) _ = _
  rw [incidenceSum_false, sub_sub_cancel, ← edgeValue_left]

theorem hubRow_eq {a : Fin (s * s)} (ha : a.val < blockSize s) (j : Fin (s * s)) :
    hubRow K s lab hs a j = F (lab a) (lab j) := by
  rw [hubRow, ← cellCoords_cellValues hK (incidenceSum K s lab false a j)
    (F (lab a) (lab j))]
  congr 1
  funext w
  rw [show incidenceSum K s lab true j a = incidenceSum K s lab false a j from
    incidenceSum_comm K s lab false a j, sub_sub_cancel,
    relayLow_eq_lineValue K s lab hs hK hF false ha]
  show edgeValue K s (F (lab a) (lab j)) w (lab a ^ s * lab j - w) = _
  rw [incidenceSum_false, ← edgeValue_left]

theorem squareColumn_eq {j : Fin (s * s)} (hj : j ∈ segSquare s) :
    squareColumn K s lab hs j = fun x => F x (lab j) := by
  rw [← interp_eq lab.injective.injOn (hF.poly_left (lab j)) (degree_lt_card_segCentral s hs),
    squareColumn]
  refine interp_congr fun a ha => ?_
  split_ifs with h
  · exact hubRow_eq hK hF h j
  · rcases mem_segCentral s ha with h' | h'
    · exact absurd h' h
    · exact (hF.square a h' j hj).symm

theorem centralRow_eq (i : Fin (s * s)) : centralRow K s lab hs i = fun y => F (lab i) y := by
  rw [← interp_eq lab.injective.injOn (hF.poly_right (lab i)) (degree_lt_card_segCentral s hs),
    centralRow]
  refine interp_congr fun b hb => ?_
  split_ifs with h
  · exact hubColumn_eq hK hF h i
  · rcases mem_segCentral s hb with h' | h'
    · exact absurd h' h
    · rw [squareColumn_eq hK hF h']

theorem centralColumn_eq (j : Fin (s * s)) :
    centralColumn K s lab hs j = fun x => F x (lab j) := by
  rw [← interp_eq lab.injective.injOn (hF.poly_left (lab j)) (degree_lt_card_segCentral s hs),
    centralColumn]
  refine interp_congr fun a ha => ?_
  split_ifs with h
  · exact hubRow_eq hK hF h j
  · rw [centralRow_eq hK hF]

theorem central_eq (side : Bool) (i : Fin (s * s)) (c : K) (j : Fin (s * s)) :
    central K s lab hs side i c j = lineValue K s lab F side i c (lab j) := by
  cases side
  · show edgeValue K s (centralRow K s lab hs i (lab j)) c (incidenceSum K s lab false i j - c) =
      edgeValue K s (F (lab i) (lab j)) c (lab i ^ s * lab j - c)
    rw [centralRow_eq hK hF, incidenceSum_false]
  · show edgeValue K s (centralColumn K s lab hs i (lab j))
        (incidenceSum K s lab false j i - c) c =
      edgeValue K s (F (lab j) (lab i)) (lab j ^ s * lab i - c) c
    rw [centralColumn_eq hK hF, incidenceSum_false]

theorem lineValue_mem_polyLE (side : Bool) (a : Fin (s * s)) (c : K) :
    lineValue K s lab F side a c ∈
      polyLE K (Message K s) ((s - 1) + ((s - 1) + (blockSize s - 1))) := by
  cases side
  · show (fun y => ∑ ab : Fin s × Fin s,
      (c ^ (s * (ab.1 : ℕ)) * (lab a ^ s * y - c) ^ (ab.2 : ℕ)) • F (lab a) y ab) ∈ _
    refine sum_mem_polyLE _ fun ab _ => ?_
    have hb := ab.2.2
    have h1 := Submodule.smul_mem _ (c ^ (s * (ab.1 : ℕ)))
      (affine_pow_mem_polyLE (lab a ^ s) c (ab.2 : ℕ))
    have h2 := smul_mem_polyLE (polyLE_mono (d' := s - 1) (by omega) h1)
      (apply_mem_polyLE (hF.poly_right (lab a)) ab)
    exact h2
  · show (fun x => ∑ ab : Fin s × Fin s,
      ((x ^ s * lab a - c) ^ (s * (ab.1 : ℕ)) * c ^ (ab.2 : ℕ)) • F x (lab a) ab) ∈ _
    refine sum_mem_polyLE _ fun ab _ => ?_
    have hb := ab.1.2
    have h1 := Submodule.smul_mem _ (c ^ (ab.2 : ℕ))
      (affine_pow_mem_polyLE (lab a ^ s) (c ^ s) (ab.1 : ℕ))
    have h2 := smul_mem_polyLE (polyLE_mono (d' := s - 1) (by omega) h1)
      (apply_mem_polyLE (hF.poly_left (lab a)) ab)
    convert h2 using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [pow_mul, hK.mul_sub_pow]
    ring

theorem relayHigh_eq_lineValue_aux (n : ℕ) : ∀ (side : Bool) (a : Fin (s * s)), a.val = n →
    s * s - blockSize s ≤ n → ∀ c,
      relayHigh K s lab hs side a c = lineValue K s lab F side a c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro side a han ha c
  have hA := blockSize_lt s hs
  have hA1 := one_le_blockSize s hs
  have hT : (s - 1) + ((s - 1) + (blockSize s - 1)) < (nodesHigh s a).card := by
    rw [nodesHigh, card_segment s _ _ (by omega)]
    omega
  unfold relayHigh
  rw [← interp_eq lab.injective.injOn (lineValue_mem_polyLE hK hF side a c) hT, relay_eq]
  refine interp_congr fun b hb => ?_
  rw [nodesHigh, mem_segment] at hb
  split_ifs with h
  · have := ih b.val (by omega) (!side) b rfl h.1 (incidenceSum K s lab side a b - c)
    unfold relayHigh at this
    rw [this, lineValue_symm]
  · simp only [baseHigh]
    split_ifs with h'
    · rw [relayLow_eq_lineValue K s lab hs hK hF (!side) h', lineValue_symm]
    · rw [central_eq hK hF, lineValue_symm]

theorem relayHigh_eq_lineValue (side : Bool) {a : Fin (s * s)} (ha : s * s - blockSize s ≤ a.val)
    (c : K) : relayHigh K s lab hs side a c = lineValue K s lab F side a c :=
  relayHigh_eq_lineValue_aux hK hF a.val side a rfl ha c

end Truth

theorem relayHigh_terminal (hK : IsFrobeniusSquare K s) (σ : Session K s) :
    relayHigh K s lab hs (!σ.1) (highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega))
      (incidenceSum K s lab σ.1 (lowIndex s hs σ.2.1.1)
        (highIndex s hs σ.2.1.2 (by have := σ.2.1.2.2; omega)) - σ.2.2)
      (lab (lowIndex s hs σ.2.1.1)) = Pi.single (σ, 0) 1 := by
  obtain ⟨F, hF⟩ := exists_cellExtension K s lab hs hK
  obtain ⟨side, ⟨e, l⟩, c⟩ := σ
  have hA := blockSize_lt s hs
  have hl := l.2
  have he := e.2
  have hhigh : s * s - blockSize s ≤ (highIndex s hs l (by omega)).val := by
    simp only [highIndex]
    omega
  have hlow : (lowIndex s hs e).val < blockSize s := e.2
  have hdem := isDemandCell_session K s hs (side, ⟨e, l⟩, c)
  simp only at hdem ⊢
  rw [relayHigh_eq_lineValue hK hF _ hhigh, lineValue_symm,
    ← relayLow_eq_lineValue K s lab hs hK hF side hlow, relayLow,
    relay_node_base K s lab _ _ _ side _ c ((mem_nodesLow s hs hlow).mpr (Or.inr hdem))
      (by simp only [lowIndex, highIndex]; omega)]
  simp only [baseLow, hlow, hdem, and_self, ↓reduceDIte]
  congr 2
  refine Prod.ext rfl (Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))) rfl)
  simp only [lowSession, highIndex]
  omega

end

end B0079
