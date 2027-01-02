module

public import B0209.CloneGraph
public import B0189.MagicSquare.Projections
public import B0189.ProjectiveRank.Laws

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare Matrix
open scoped Kronecker ComplexOrder

theorem pairing_eq_zero {s t : SquareOutcome} (h : ¬ squareConfusable s t) : pairing s t = 0 := by
  obtain ⟨i, a⟩ := s
  obtain ⟨j, b⟩ := t
  by_cases hij : i = j
  · subst hij
    exact pairing_context i a b (fun e => h (Or.inl (by rw [e])))
  · by_cases u : squareDisagreement (i, a) (j, b)
    · exact pairing_disagreement u
    · by_cases v : squareDisagreement (j, b) (i, a)
      · rw [pairing_symm]
        exact pairing_disagreement v
      · exact absurd (Or.inr ⟨hij, u, v⟩) h

def coordinate (s : SquareOutcome) : Fin 4 → Fin 5 :=
  match s.1 with
  | 0 => Fin.castSucc
  | 1 => fun _ => if s.2.1 then (if s.2.2 then 4 else 3) else (if s.2.2 then 2 else 0)
  | 2 => fun _ => if s.2.1 then (if s.2.2 then 1 else 3) else (if s.2.2 then 4 else 2)
  | 3 => if s.2.2 then ![1, 3, 0, 0] else ![0, 2, 0, 0]
  | 4 => if s.2.2 then ![1, 4, 0, 0] else ![0, 3, 0, 0]
  | 5 => if s.2.2 then ![1, 2, 0, 0] else ![0, 4, 0, 0]

theorem coordinate_injective : ∀ (s : SquareOutcome) (a b : Fin 4), a.val < overlap s →
    b.val < overlap s → coordinate s a = coordinate s b → a = b := by decide +kernel

theorem coordinate_confusable : ∀ (s t : SquareOutcome) (a b : Fin 4), s ≠ t →
    a.val < overlap s → b.val < overlap t → coordinate s a = coordinate t b →
      squareConfusable s t := by decide +kernel

theorem overlap_le : ∀ s : SquareOutcome, overlap s ≤ 4 := by decide +kernel

abbrev LineIndex := (Fin 4 × Fin 59) ⊕ Fin 5

def extraIndex (x : SquareCopy) : Fin 4 := ⟨(x.2.val - 59) % 4, Nat.mod_lt _ (by norm_num)⟩

theorem extraIndex_val {s : SquareOutcome} {k : Fin (squareMultiplicity s)} (h : ¬ k.val < 59) :
    (extraIndex ⟨s, k⟩).val = k.val - 59 ∧ (extraIndex ⟨s, k⟩).val < overlap s := by
  have h0 := k.isLt
  have h1 := multiplicity_eq s
  have h2 := overlap_le s
  have h3 : k.val - 59 < 4 := by omega
  refine ⟨Nat.mod_eq_of_lt h3, ?_⟩
  change (k.val - 59) % 4 < overlap s
  rw [Nat.mod_eq_of_lt h3]
  omega

def lineProjection (x : SquareCopy) : Matrix LineIndex LineIndex ℂ :=
  if h : x.2.val < 59 then
    fromBlocks (pureProjection x.1 ⊗ₖ single (⟨x.2.val, h⟩ : Fin 59) ⟨x.2.val, h⟩ (1 : ℂ)) 0 0 0
  else fromBlocks 0 0 0
    (single (coordinate x.1 (extraIndex x)) (coordinate x.1 (extraIndex x)) (1 : ℂ))

theorem pureProjection_isStarProjection (s : SquareOutcome) :
    IsStarProjection (pureProjection s) :=
  ⟨pureProjection_squared s, (pureProjection_positive s).isHermitian⟩

theorem single_isStarProjection {κ : Type} [Fintype κ] [DecidableEq κ] (i : κ) :
    IsStarProjection (single i i (1 : ℂ)) :=
  ⟨by rw [IsIdempotentElem, single_mul_single_same, mul_one], isSelfAdjoint_single_one i⟩

theorem pureProjection_trace (s : SquareOutcome) : (pureProjection s).trace = 1 := by
  have h : (weight s : ℂ) ≠ 0 := by exact_mod_cast (weight_pos s).ne'
  rw [pureProjection, trace_smul, trace_mul_comm, ket_mul, pairing_self, trace_smul, trace_one]
  simp [h]

theorem lineProjection_isStarProjection (x : SquareCopy) :
    IsStarProjection (lineProjection x) := by
  unfold lineProjection
  split_ifs
  · exact isStarProjection_fromBlocks (isStarProjection_kronecker
      (pureProjection_isStarProjection _) (single_isStarProjection _)) (IsStarProjection.zero _)
  · exact isStarProjection_fromBlocks (IsStarProjection.zero _) (single_isStarProjection _)

theorem lineProjection_trace (x : SquareCopy) : (lineProjection x).trace = 1 := by
  unfold lineProjection
  split_ifs
  · rw [trace_fromBlocks, trace_kronecker, pureProjection_trace, trace_single_eq_same]
    simp
  · rw [trace_fromBlocks, trace_single_eq_same]
    simp

theorem lineProjection_mul {x y : SquareCopy} (hxy : x ≠ y)
    (h : x.1 = y.1 ∨ ¬ squareConfusable x.1 y.1) : lineProjection x * lineProjection y = 0 := by
  obtain ⟨s, k⟩ := x
  obtain ⟨t, l⟩ := y
  unfold lineProjection
  dsimp only at h ⊢
  split_ifs with hk hl hl
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [← mul_kronecker_mul]
    by_cases hv : k.val = l.val
    · have hst : s ≠ t := by
        rintro rfl
        exact hxy (by rw [Fin.ext hv])
      have hp := pairing_eq_zero (h.resolve_left hst)
      rw [pureProjection_mul hp, zero_kronecker, fromBlocks_zero]
    · rw [single_mul_single_of_ne (h := show (⟨k.val, hk⟩ : Fin 59) ≠ ⟨l.val, hl⟩ from
        fun e => hv (congrArg Fin.val e)), kronecker_zero,
        fromBlocks_zero]
  · rw [fromBlocks_multiply]
    simp
  · rw [fromBlocks_multiply]
    simp
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hne : coordinate s (extraIndex ⟨s, k⟩) ≠ coordinate t (extraIndex ⟨t, l⟩) := by
      intro he
      obtain ⟨ha, ha'⟩ := extraIndex_val hk
      obtain ⟨hb, hb'⟩ := extraIndex_val hl
      by_cases hst : s = t
      · subst hst
        have e := coordinate_injective s _ _ ha' hb' he
        have e' := congrArg Fin.val e
        apply hxy
        have : k = l := Fin.ext (by omega)
        rw [this]
      · exact (h.resolve_left hst) (coordinate_confusable s t _ _ hst ha' hb' he)
    rw [single_mul_single_of_ne (h := hne), fromBlocks_zero]

theorem magic_projective_upper {G : Graph} (h : IsCloneGraph G squareMultiplicity) :
    complementProjectiveRank G ≤ 241 := by
  obtain ⟨e, he⟩ := h
  have hmem := div_mem_projectiveValues_of_matrix (R := G.rel) one_pos
    (fun v => lineProjection (e v)) (fun v => lineProjection_isStarProjection _)
    (fun v => by rw [lineProjection_trace, Nat.cast_one])
    (fun v w hvw => lineProjection_mul (fun h' => hvw ((he v w).2 (Or.inl (e.injective h'))))
      (or_iff_not_imp_left.mpr fun hne hc => hvw ((he v w).2 (Or.inr ⟨hne, hc⟩))))
  rw [complementProjectiveRank_eq]
  refine (csInf_le (projectiveValues_bddBelow _) hmem).trans_eq ?_
  norm_num [LineIndex, Fintype.card_sum, Fintype.card_prod]

def quadruple : Fin 16 → Fin 4 → SquareOutcome :=
  ![![(2, false, false), (3, false, false), (4, false, false), (5, false, true)],
    ![(1, true, true), (2, true, false), (3, false, true), (5, false, false)],
    ![(1, true, true), (2, false, true), (4, false, true), (5, false, false)],
    ![(1, true, false), (2, true, true), (3, false, true), (5, false, true)],
    ![(1, false, true), (2, false, true), (3, false, false), (4, false, true)],
    ![(1, false, true), (2, false, false), (3, false, false), (5, false, true)],
    ![(1, false, false), (3, false, false), (4, false, false), (5, false, false)],
    ![(1, false, false), (2, true, false), (4, false, false), (5, false, false)],
    ![(1, false, false), (2, false, true), (3, false, false), (5, false, false)],
    ![(0, true, false), (1, true, true), (2, true, true), (4, false, true)],
    ![(0, true, false), (1, true, false), (2, true, false), (4, false, false)],
    ![(0, true, false), (1, true, false), (2, false, false), (4, false, false)],
    ![(0, true, false), (1, false, true), (2, true, true), (4, false, true)],
    ![(0, false, true), (1, true, true), (2, true, true), (3, false, true)],
    ![(0, false, true), (1, true, false), (2, true, false), (3, false, true)],
    ![(0, false, true), (1, false, false), (2, false, true), (3, false, false)]]

def setMultiplicity : Fin 16 → ℕ := ![2, 1, 1, 1, 2, 5, 2, 1, 3, 4, 2, 1, 1, 2, 4, 2]

def firstCopySet : Fin 16 → ℕ := ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

abbrev SetIndex := Σ K : Fin 16, Fin (setMultiplicity K)

abbrev SeventeenVertex := Σ s : SquareOutcome, Fin (seventeenMultiplicity s)

def member (v : SeventeenVertex) (c : SetIndex) : Bool :=
  decide (∃ i, quadruple c.1 i = v.1) &&
    (decide (v.1 ≠ (3, false, false)) || decide (v.2.val = firstCopySet c.1))

theorem member_card : ∀ v : SeventeenVertex,
    (Finset.univ.filter fun c => member v c = true).card = 8 := by decide +kernel

theorem member_confusable : ∀ (v w : SeventeenVertex) (c : SetIndex), member v c = true →
    member w c = true → v = w ∨ (v.1 ≠ w.1 ∧ squareConfusable v.1 w.1) := by decide +kernel

theorem setIndex_card : Fintype.card SetIndex = 34 := by decide +kernel

theorem diagonal_indicator_isStarProjection {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : κ → Bool) : IsStarProjection (diagonal fun c => if p c = true then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_⟩
  · change diagonal _ * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext c
    by_cases h : p c = true <;> simp [h]
  · change (diagonal _)ᴴ = diagonal _
    rw [diagonal_conjTranspose]
    congr 1
    funext c
    by_cases h : p c = true <;> simp [h]

def setProjection (v : SeventeenVertex) : Matrix SetIndex SetIndex ℂ :=
  diagonal fun c => if member v c = true then (1 : ℂ) else 0

theorem setProjection_trace (v : SeventeenVertex) : (setProjection v).trace = 8 := by
  rw [setProjection, trace_diagonal, Finset.sum_boole, member_card]
  norm_num

theorem setProjection_mul {v w : SeventeenVertex}
    (h : ¬ (v = w ∨ (v.1 ≠ w.1 ∧ squareConfusable v.1 w.1))) :
    setProjection v * setProjection w = 0 := by
  rw [setProjection, setProjection, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext c
  by_cases hv : member v c = true
  · by_cases hw : member w c = true
    · exact absurd (member_confusable v w c hv hw) h
    · simp [hw]
  · simp [hv]

theorem seventeen_projective_upper : complementProjectiveRank seventeenGraph ≤ 17 / 4 := by
  rw [seventeenGraph_eq]
  obtain ⟨e, he⟩ := isCloneGraph_cloneGraph seventeenMultiplicity
  have hmem := div_mem_projectiveValues_of_matrix (R := (cloneGraph seventeenMultiplicity).rel)
    (r := 8) (by norm_num) (fun v => setProjection (e v))
    (fun v => diagonal_indicator_isStarProjection (member (e v)))
    (fun v => by rw [setProjection_trace]; norm_num)
    (fun v w hvw => setProjection_mul (fun h' => hvw ((he v w).2 (by
      rcases h' with h' | h'
      · exact Or.inl (e.injective h')
      · exact Or.inr h'))))
  rw [complementProjectiveRank_eq]
  refine (csInf_le (projectiveValues_bddBelow _) hmem).trans_eq ?_
  rw [setIndex_card]
  norm_num

end B0209
