module

public import B0079.Biaffine.Protocol
public import B0079.Schedule.Transfer

@[expose] public section

namespace B0079

noncomputable section

variable (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℕ) (lab : Fin (s * s) ≃ K)
  (hs : 2 ≤ s)

def Sends (a b : Fin (s * s)) : Prop :=
  a.val < b.val ∧ ¬ IsDemandCell s a b ∧ (a.val < blockSize s ∨ s * s ≤ b.val + blockSize s)

instance (a b : Fin (s * s)) : Decidable (Sends s a b) := by
  unfold Sends
  infer_instance

abbrev Transmission :=
  {g : Bool × Fin (s * s) × K × Fin (s * s) // Sends s g.2.1 g.2.2.2} ⊕
    {p : Bool × Fin (s * s) × K × Fin (s * s) × Fin 3 // IsPathPair s p.2.1 p.2.2.2.1}

def pathVertex (side : Bool) (i : Fin (s * s)) (c : K) (j : Fin (s * s)) :
    ℕ → BiaffineVertex (s * s) K
  | 0 => .base side i c
  | 1 => .path side i c j false
  | 2 => .path side i c j true
  | _ => .hub

def senderOf : Transmission K s → BiaffineVertex (s * s) K
  | .inl ⟨(side, a, c, _), _⟩ => .base side a c
  | .inr ⟨(side, i, c, j, k), _⟩ =>
      if j.val < blockSize s then pathVertex K s side i c j k.val
      else pathVertex K s side i c j (3 - k.val)

def receiverOf : Transmission K s → BiaffineVertex (s * s) K
  | .inl ⟨(side, a, c, b), _⟩ => .base (!side) b (incidenceSum K s lab side a b - c)
  | .inr ⟨(side, i, c, j, k), _⟩ =>
      if j.val < blockSize s then pathVertex K s side i c j (k.val + 1)
      else pathVertex K s side i c j (2 - k.val)

def timeOf : Transmission K s → ℕ
  | .inl ⟨(_, a, _, _), _⟩ =>
      if a.val < blockSize s then a.val
      else if a.val + blockSize s < s * s then blockSize s + 6 else blockSize s + 7 + a.val
  | .inr ⟨(_, _, _, j, k), _⟩ =>
      if j.val < blockSize s then blockSize s + k.val else blockSize s + 3 + k.val

def coeffOf : Transmission K s → Message K s
  | .inl ⟨(side, a, c, b), _⟩ =>
      if a.val < blockSize s then relayLow K s lab hs side a c (lab b)
      else if a.val + blockSize s < s * s then central K s lab hs side a c b
      else relayHigh K s lab hs side a c (lab b)
  | .inr ⟨(side, i, c, j, _), _⟩ =>
      if j.val < blockSize s then
        relayLow K s lab hs (!side) j (incidenceSum K s lab side i j - c) (lab i)
      else central K s lab hs side i c j

abbrev know (v : BiaffineVertex (s * s) K) (n : ℕ) :
    Submodule K (Session K s × Fin 1 → K) :=
  knowledge K (biaffineNetwork K s lab hs) (receiverOf K s lab) (timeOf K s)
    (coeffOf K s lab hs) v n

theorem coeffOf_mem (t : Transmission K s) {v : BiaffineVertex (s * s) K} {n : ℕ}
    (hv : receiverOf K s lab t = v) (hn : timeOf K s t < n) :
    coeffOf K s lab hs t ∈ know K s lab hs v n :=
  coeff_mem_knowledge (N := biaffineNetwork K s lab hs) _ _ _ t hv hn

omit [Fintype K] [DecidableEq K] in
theorem receiverOf_gamma (side : Bool) (a b : Fin (s * s)) (c : K) (h : Sends s b a) :
    receiverOf K s lab (.inl ⟨((!side), b, incidenceSum K s lab side a b - c, a), h⟩) =
      .base side a c := by
  simp only [receiverOf, Bool.not_not, incidenceSum_comm, sub_sub_cancel]

include hs in
theorem not_isDemandCell_of_low {a b : Fin (s * s)} (ha : a.val < blockSize s)
    (hb : b.val + blockSize s < s * s) : ¬ IsDemandCell s a b := by
  have := blockSize_lt s hs
  have := b.2
  unfold IsDemandCell
  omega

theorem relayLow_mem_know (side : Bool) {a : Fin (s * s)} (ha : a.val < blockSize s) (c y : K) :
    relayLow K s lab hs side a c y ∈ know K s lab hs (.base side a c) a.val := by
  have hA := blockSize_lt s hs
  unfold relayLow
  rw [relay_eq]
  refine interp_mem_submodule _ (fun b _ => ?_) y
  split_ifs with h
  · have hS : Sends s b a := ⟨h.2, not_isDemandCell_of_low s hs (by omega) (by omega),
      Or.inl (by omega)⟩
    have := coeffOf_mem K s lab hs (.inl ⟨((!side), b, incidenceSum K s lab side a b - c, a), hS⟩)
      (receiverOf_gamma K s lab side a b c hS) (n := a.val)
      (by simp [timeOf, show b.val < blockSize s by omega]; omega)
    convert this using 1
    simp [coeffOf, show b.val < blockSize s by omega, relayLow]
  · unfold baseLow
    split_ifs with hd
    · exact single_mem_knowledge (N := biaffineNetwork K s lab hs) _ _ _ _ rfl
    · exact Submodule.zero_mem _

def IsMiddle (i : Fin (s * s)) : Prop := blockSize s ≤ i.val ∧ i.val + blockSize s < s * s

include hs in
omit [Field K] [Fintype K] [DecidableEq K] in
theorem isMiddle_of_mem_segSquare {a : Fin (s * s)} (ha : a ∈ segSquare s) : IsMiddle s a := by
  have := blockSize_lt s hs
  rw [segSquare, mem_segment] at ha
  unfold IsMiddle
  omega

theorem hub_mem (side : Bool) {i j : Fin (s * s)} (hi : IsMiddle s i)
    (hj : j.val < blockSize s) (c : K) :
    relayLow K s lab hs (!side) j (incidenceSum K s lab side i j - c) (lab i) ∈
      know K s lab hs .hub (blockSize s + 3) := by
  have hP : IsPathPair s i j := ⟨hi, Or.inl hj⟩
  have := coeffOf_mem K s lab hs (.inr ⟨(side, i, c, j, 2), hP⟩) (v := .hub)
    (n := blockSize s + 3) (by simp only [receiverOf, hj, ↓reduceIte]; rfl)
    (by simp only [timeOf, hj, ↓reduceIte]; show blockSize s + 2 < blockSize s + 3; omega)
  convert this using 1
  simp [coeffOf, hj]

abbrev hubSpan : Submodule K (CellVector K s) :=
  Submodule.pi Set.univ fun _ => know K s lab hs .hub (blockSize s + 3)

theorem hubColumn_mem {i b : Fin (s * s)} (hi : IsMiddle s i) (hb : b.val < blockSize s) :
    hubColumn K s lab hs i b ∈ hubSpan K s lab hs := by
  rw [Submodule.mem_pi]
  intro ab _
  exact Submodule.sum_mem _ fun w _ =>
    Submodule.smul_mem _ _ (hub_mem K s lab hs false hi hb w)

theorem hubRow_mem {a j : Fin (s * s)} (ha : a.val < blockSize s) (hj : IsMiddle s j) :
    hubRow K s lab hs a j ∈ hubSpan K s lab hs := by
  rw [Submodule.mem_pi]
  intro ab _
  exact Submodule.sum_mem _ fun w _ =>
    Submodule.smul_mem _ _ (hub_mem K s lab hs true hj ha _)

theorem squareColumn_mem {j : Fin (s * s)} (hj : j ∈ segSquare s) (x : K) :
    squareColumn K s lab hs j x ∈ hubSpan K s lab hs := by
  refine interp_mem_submodule _ (fun a _ => ?_) x
  split_ifs with h
  · exact hubRow_mem K s lab hs h (isMiddle_of_mem_segSquare s hs hj)
  · exact Submodule.zero_mem _

theorem centralRow_mem {i : Fin (s * s)} (hi : IsMiddle s i) (y : K) :
    centralRow K s lab hs i y ∈ hubSpan K s lab hs := by
  refine interp_mem_submodule _ (fun b hb => ?_) y
  split_ifs with h
  · exact hubColumn_mem K s lab hs hi h
  · exact squareColumn_mem K s lab hs ((mem_segCentral s hb).resolve_left h) _

theorem centralColumn_mem {j : Fin (s * s)} (hj : IsMiddle s j) (x : K) :
    centralColumn K s lab hs j x ∈ hubSpan K s lab hs := by
  refine interp_mem_submodule _ (fun a ha => ?_) x
  split_ifs with h
  · exact hubRow_mem K s lab hs h hj
  · exact centralRow_mem K s lab hs
      (isMiddle_of_mem_segSquare s hs ((mem_segCentral s ha).resolve_left h)) _

theorem central_mem (side : Bool) {i : Fin (s * s)} (hi : IsMiddle s i) (c : K)
    (j : Fin (s * s)) : central K s lab hs side i c j ∈ know K s lab hs .hub (blockSize s + 3) := by
  unfold central
  split_ifs
  · exact Submodule.sum_mem _ fun ab _ => Submodule.smul_mem _ _
      (Submodule.mem_pi.mp (centralColumn_mem K s lab hs hi _) ab (Set.mem_univ _))
  · exact Submodule.sum_mem _ fun ab _ => Submodule.smul_mem _ _
      (Submodule.mem_pi.mp (centralRow_mem K s lab hs hi _) ab (Set.mem_univ _))

theorem relayHigh_mem_know (side : Bool) {a : Fin (s * s)} (ha : s * s ≤ a.val + blockSize s)
    (c y : K) :
    relayHigh K s lab hs side a c y ∈
      know K s lab hs (.base side a c) (blockSize s + 7 + a.val) := by
  have hA := blockSize_lt s hs
  have ha2 := a.2
  unfold relayHigh
  rw [relay_eq]
  refine interp_mem_submodule _ (fun b hb => ?_) y
  rw [nodesHigh, mem_segment] at hb
  split_ifs with h
  · have hS : Sends s b a := ⟨h.2, by unfold IsDemandCell; omega, Or.inr (by omega)⟩
    have := coeffOf_mem K s lab hs (.inl ⟨((!side), b, incidenceSum K s lab side a b - c, a), hS⟩)
      (receiverOf_gamma K s lab side a b c hS) (n := blockSize s + 7 + a.val)
      (by simp [timeOf, show ¬ b.val < blockSize s by omega,
        show ¬ b.val + blockSize s < s * s by omega]; exact h.2)
    convert this using 1
    simp [coeffOf, show ¬ b.val < blockSize s by omega,
      show ¬ b.val + blockSize s < s * s by omega, relayHigh]
  · unfold baseHigh
    split_ifs with h'
    · have hS : Sends s b a := ⟨by omega, by unfold IsDemandCell; omega, Or.inl h'⟩
      have := coeffOf_mem K s lab hs
        (.inl ⟨((!side), b, incidenceSum K s lab side a b - c, a), hS⟩)
        (receiverOf_gamma K s lab side a b c hS) (n := blockSize s + 7 + a.val)
        (by simp [timeOf, h']; omega)
      convert this using 1
      simp [coeffOf, h']
    · have hS : Sends s b a := ⟨by omega, by unfold IsDemandCell; omega, Or.inr (by omega)⟩
      have := coeffOf_mem K s lab hs
        (.inl ⟨((!side), b, incidenceSum K s lab side a b - c, a), hS⟩)
        (receiverOf_gamma K s lab side a b c hS) (n := blockSize s + 7 + a.val)
        (by simp [timeOf, h', show b.val + blockSize s < s * s by omega]; omega)
      convert this using 1
      simp [coeffOf, h', show b.val + blockSize s < s * s by omega]

theorem causal_of (t : Transmission K s) :
    coeffOf K s lab hs t ∈ know K s lab hs (senderOf K s t) (timeOf K s t) := by
  have hA := blockSize_lt s hs
  rcases t with ⟨⟨side, a, c, b⟩, hS⟩ | ⟨⟨side, i, c, j, k⟩, hP⟩
  · have hb := b.2
    replace hS : Sends s a b := hS
    simp only [coeffOf, senderOf, timeOf]
    split_ifs with h1 h2
    · exact relayLow_mem_know K s lab hs side h1 c (lab b)
    · have hjb : ¬ b.val < blockSize s := by have := hS.1; omega
      have hP : IsPathPair s a b := ⟨⟨by omega, h2⟩, Or.inr (by have := hS.2.2; omega)⟩
      have := coeffOf_mem K s lab hs (.inr ⟨(side, a, c, b, 2), hP⟩) (v := .base side a c)
        (n := blockSize s + 6) (by simp only [receiverOf, hjb, ↓reduceIte]; rfl)
        (by simp only [timeOf, hjb, ↓reduceIte]; show blockSize s + 3 + 2 < blockSize s + 6; omega)
      convert this using 1
      simp [coeffOf, hjb]
    · exact relayHigh_mem_know K s lab hs side (by omega) c (lab b)
  · have hP' : IsPathPair s i j := hP
    obtain ⟨hi, hj⟩ := hP'
    by_cases hjA : j.val < blockSize s
    · fin_cases k
      · have hS : Sends s j i := ⟨by omega, not_isDemandCell_of_low s hs hjA hi.2, Or.inl hjA⟩
        have := coeffOf_mem K s lab hs
          (.inl ⟨((!side), j, incidenceSum K s lab side i j - c, i), hS⟩)
          (receiverOf_gamma K s lab side i j c hS) (n := blockSize s)
          (by simp [timeOf, hjA])
        convert this using 1 <;>
          first
          | (simp [coeffOf, hjA]; done)
          | (congr 1 <;> simp [senderOf, timeOf, hjA, pathVertex])
      · have := coeffOf_mem K s lab hs (.inr ⟨(side, i, c, j, 0), ⟨hi, hj⟩⟩)
          (v := .path side i c j false) (n := blockSize s + 1)
          (by simp only [receiverOf, hjA, ↓reduceIte]; rfl) (by simp [timeOf, hjA])
        convert this using 1 <;>
          first
          | (simp [coeffOf, hjA]; done)
          | (congr 1 <;> simp [senderOf, timeOf, hjA, pathVertex])
      · have := coeffOf_mem K s lab hs (.inr ⟨(side, i, c, j, 1), ⟨hi, hj⟩⟩)
          (v := .path side i c j true) (n := blockSize s + 2)
          (by simp only [receiverOf, hjA, ↓reduceIte]; rfl) (by simp [timeOf, hjA])
        convert this using 1 <;>
          first
          | (simp [coeffOf, hjA]; done)
          | (congr 1 <;> simp [senderOf, timeOf, hjA, pathVertex])
    · fin_cases k
      · have := central_mem K s lab hs side hi c j
        convert this using 1 <;>
          first
          | (simp [coeffOf, hjA]; done)
          | (congr 1 <;> simp [senderOf, timeOf, hjA, pathVertex])
      · have := coeffOf_mem K s lab hs (.inr ⟨(side, i, c, j, 0), ⟨hi, hj⟩⟩)
          (v := .path side i c j true) (n := blockSize s + 4)
          (by simp only [receiverOf, hjA, ↓reduceIte]; rfl) (by simp [timeOf, hjA])
        convert this using 1 <;>
          first
          | (simp [coeffOf, hjA]; done)
          | (congr 1 <;> simp [senderOf, timeOf, hjA, pathVertex])
      · have := coeffOf_mem K s lab hs (.inr ⟨(side, i, c, j, 1), ⟨hi, hj⟩⟩)
          (v := .path side i c j false) (n := blockSize s + 5)
          (by simp only [receiverOf, hjA, ↓reduceIte]; rfl) (by simp [timeOf, hjA])
        convert this using 1 <;>
          first
          | (simp [coeffOf, hjA]; done)
          | (congr 1 <;> simp [senderOf, timeOf, hjA, pathVertex])
theorem adj_of (t : Transmission K s) :
    (biaffineNetwork K s lab hs).graph.Adj (senderOf K s t) (receiverOf K s lab t) := by
  show (SimpleGraph.fromRel (biaffineRel K s lab)).Adj _ _
  rw [SimpleGraph.fromRel_adj]
  rcases t with ⟨⟨side, a, c, b⟩, hS⟩ | ⟨⟨side, i, c, j, k⟩, hP⟩
  · replace hS : Sends s a b := hS
    exact ⟨by simp [senderOf, receiverOf], Or.inl ⟨rfl, add_sub_cancel c _, hS.2.1⟩⟩
  · replace hP : IsPathPair s i j := hP
    by_cases hjA : j.val < blockSize s <;> fin_cases k <;>
      simp [senderOf, receiverOf, hjA, pathVertex, biaffineRel, hP]

omit [Fintype K] [DecidableEq K] in
theorem edge_injective :
    Function.Injective fun t : Transmission K s => s(senderOf K s t, receiverOf K s lab t) := by
  rintro (⟨⟨side, a, c, b⟩, hS⟩ | ⟨⟨side, i, c, j, k⟩, hP⟩)
    (⟨⟨side', a', c', b'⟩, hS'⟩ | ⟨⟨side', i', c', j', k'⟩, hP'⟩) h
  · replace hS : Sends s a b := hS
    replace hS' : Sends s a' b' := hS'
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl, rfl⟩ := BiaffineVertex.base.inj h1
      obtain ⟨-, rfl, -⟩ := BiaffineVertex.base.inj h2
      rfl
    · obtain ⟨-, rfl, -⟩ := BiaffineVertex.base.inj h1
      obtain ⟨-, rfl, -⟩ := BiaffineVertex.base.inj h2
      exact absurd (hS.1.trans hS'.1) (lt_irrefl _)
  · by_cases hj' : j'.val < blockSize s <;> fin_cases k' <;>
      simp [senderOf, receiverOf, hj', pathVertex] at h
  · by_cases hj : j.val < blockSize s <;> fin_cases k <;>
      simp [senderOf, receiverOf, hj, pathVertex] at h
  · by_cases hj : j.val < blockSize s <;> by_cases hj' : j'.val < blockSize s <;>
      fin_cases k <;> fin_cases k' <;>
      simp only [senderOf, receiverOf, hj, hj', ↓reduceIte] at h <;>
      simp_all [pathVertex] <;> omega

theorem decodes_of (hK : IsFrobeniusSquare K s) (σ : Session K s) (j : Fin 1) :
    ∃ n, (Pi.single (σ, j) 1 : Session K s × Fin 1 → K) ∈
      know K s lab hs (sessionTerminal K s lab hs σ) n := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hl := σ.2.1.2.2
  refine ⟨blockSize s + 7 + (s * s - 1 - σ.2.1.2.val), ?_⟩
  rw [← relayHigh_terminal K s lab hs hK σ]
  exact relayHigh_mem_know K s lab hs (!σ.1) (by simp only [highIndex]; omega) _ _

def biaffineCode (hK : IsFrobeniusSquare K s) :
    ScheduledCode K (biaffineNetwork K s lab hs) 1 1 where
  ι := Transmission K s
  sender := senderOf K s
  receiver := receiverOf K s lab
  time := timeOf K s
  coeff := coeffOf K s lab hs
  adj := adj_of K s lab hs
  causal := causal_of K s lab hs
  decodes := decodes_of K s lab hs hK
  usage u v := by
    rw [Fintype.card_le_one_iff]
    intro x y
    exact Subtype.ext (edge_injective K s lab (x.2.trans y.2.symm))

end

end B0079
