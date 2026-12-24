module

public import B0083.DegreeReduction.Basic

@[expose] public section

namespace B0083

open B0073 B0073.Network

namespace Network

open Classical

noncomputable section

variable {N : Network}

theorem degreeReductionEnds_fst_ne_snd (hN : N.IsSimple) (e : DegreeReductionEdge N) :
    (degreeReductionEnds N e).1 ≠ (degreeReductionEnds N e).2 := by
  intro h
  rcases e with e | x | ⟨π, i, b⟩
  · have h' : dartImage N (e, true) = dartImage N (e, false) := h
    have h'' := congrArg (contractVertex N) h'
    rw [contractVertex_dartImage, contractVertex_dartImage, tail_true, tail_false] at h''
    exact hN.1 e h''
  · simp [degreeReductionEnds] at h
  · have h' : predecessor N π i b = .inr (.inr (π, i, b)) := h
    have := (predecessor_eq_path_iff.mp h').2.1
    omega

theorem eq_of_degreeReductionEnds (hN : N.IsSimple) (e f : DegreeReductionEdge N)
    (key : ((degreeReductionEnds N e).1 = (degreeReductionEnds N f).1 ∧
        (degreeReductionEnds N e).2 = (degreeReductionEnds N f).2) ∨
      ((degreeReductionEnds N e).1 = (degreeReductionEnds N f).2 ∧
        (degreeReductionEnds N e).2 = (degreeReductionEnds N f).1)) : e = f := by
  rcases e with e | x | ⟨π, i, b⟩ <;> rcases f with f | y | ⟨σ, j, c⟩ <;>
    simp only [degreeReductionEnds] at key
  · have hc : N.ends e = N.ends f ∨ N.ends e = (N.ends f).swap := by
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have a := congrArg (contractVertex N) h1
        have b := congrArg (contractVertex N) h2
        rw [contractVertex_dartImage, contractVertex_dartImage, tail_true, tail_true] at a
        rw [contractVertex_dartImage, contractVertex_dartImage, tail_false, tail_false] at b
        exact Prod.ext a b
      · right
        have a := congrArg (contractVertex N) h1
        have b := congrArg (contractVertex N) h2
        rw [contractVertex_dartImage, contractVertex_dartImage, tail_true, tail_false] at a
        rw [contractVertex_dartImage, contractVertex_dartImage, tail_false, tail_true] at b
        exact Prod.ext a b
    rw [hN.2 e f hc]
  · rcases key with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 (dartImage_ne_path _ _)
  · rcases key with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 (dartImage_ne_path _ _)
    · exact absurd h1 (dartImage_ne_path _ _)
  · rcases key with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1.symm (dartImage_ne_path _ _)
  · rcases key with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h1' := Prod.mk.inj (Sum.inr_injective (Sum.inr_injective h1))
      have h2' := (Prod.mk.inj h1'.2).1
      obtain rfl : x = y := Subtype.ext (Prod.ext h1'.1 ((dartRank N).injective h2'))
      rfl
    · simp at h1
  · rcases key with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
    exact absurd ((predecessor_eq_path_iff.mp h1.symm).2.2.trans
      (Prod.mk.inj (Prod.mk.inj (Sum.inr_injective (Sum.inr_injective h2))).2).2.symm) (by decide)
  · rcases key with ⟨-, h2⟩ | ⟨-, h2⟩ <;> exact absurd h2.symm (dartImage_ne_path _ _)
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact absurd ((predecessor_eq_path_iff.mp h1).2.2.trans
      (Prod.mk.inj (Prod.mk.inj (Sum.inr_injective (Sum.inr_injective h2))).2).2) (by decide)
  · rcases key with ⟨-, h2⟩ | ⟨h1, h2⟩
    · have := Sum.inr_injective (Sum.inr_injective h2)
      rw [this]
    · have ha := (predecessor_eq_path_iff.mp h1).2.1
      have hb := (predecessor_eq_path_iff.mp h2.symm).2.1
      omega

theorem degreeReduction_isSimple (hN : N.IsSimple) : (degreeReduction N).IsSimple := by
  refine ⟨fun e => degreeReductionEnds_fst_ne_snd hN e,
    fun e f h => eq_of_degreeReductionEnds hN e f ?_⟩
  rcases h with h | h
  · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem degreeReduction_incident_terminal (v : N.V) (hv : IsTerminal N v) :
    (Finset.univ.filter fun e : DegreeReductionEdge N =>
        (degreeReductionEnds N e).1 = .inl ⟨v, hv⟩ ∨ (degreeReductionEnds N e).2 = .inl ⟨v, hv⟩) =
      (Finset.univ.filter fun e => (N.ends e).1 = v ∨ (N.ends e).2 = v).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  rcases e with e | x | ⟨π, i, b⟩
  · show (dartImage N (e, true) = .inl ⟨v, hv⟩ ∨ dartImage N (e, false) = .inl ⟨v, hv⟩) ↔ _
    rw [dartImage_eq_inl_iff, dartImage_eq_inl_iff, tail_true, tail_false]
    simp
  · simp only [degreeReductionEnds]
    simp
  · simp only [degreeReductionEnds]
    simp [predecessor_ne_inl]

theorem isLeaf_degreeReduction {v : N.V} (hv : IsTerminal N v) (h : N.IsLeaf v) :
    (degreeReduction N).IsLeaf (.inl ⟨v, hv⟩) := by
  unfold IsLeaf
  convert (congrArg Finset.card (degreeReduction_incident_terminal v hv)).trans
    ((Finset.card_map _).trans h)

theorem degreeReduction_hasLeafTerminals (h : N.HasLeafTerminals) :
    (degreeReduction N).HasLeafTerminals := by
  refine ⟨fun i j hij => h.1 ?_, fun i j hij => h.2.1 ?_, fun i j hij => h.2.2.1 i j ?_,
    fun i => ⟨?_, ?_⟩⟩
  · have hij' : (Sum.inl ⟨N.src i, i, Or.inl rfl⟩ : DegreeReductionVertex N) =
        Sum.inl ⟨N.src j, j, Or.inl rfl⟩ := hij
    exact congrArg Subtype.val (Sum.inl_injective hij')
  · have hij' : (Sum.inl ⟨N.snk i, i, Or.inr rfl⟩ : DegreeReductionVertex N) =
        Sum.inl ⟨N.snk j, j, Or.inr rfl⟩ := hij
    exact congrArg Subtype.val (Sum.inl_injective hij')
  · have hij' : (Sum.inl ⟨N.src i, i, Or.inl rfl⟩ : DegreeReductionVertex N) =
        Sum.inl ⟨N.snk j, j, Or.inr rfl⟩ := hij
    exact congrArg Subtype.val (Sum.inl_injective hij')
  · exact isLeaf_degreeReduction (N := N) (v := N.src i) ⟨i, Or.inl rfl⟩ (h.2.2.2 i).1
  · exact isLeaf_degreeReduction (N := N) (v := N.snk i) ⟨i, Or.inr rfl⟩ (h.2.2.2 i).2

def pathEdgeIndex (π : NonterminalDart N) (i : Fin (dartCount N)) (b : Bool) :
    DegreeReductionEdge N → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr y) => if y = (π, i, b) then 1 else 2

theorem incident_path {π : NonterminalDart N} {i : Fin (dartCount N)} {b : Bool}
    {e : DegreeReductionEdge N}
    (he : (degreeReductionEnds N e).1 = .inr (.inr (π, i, b)) ∨
      (degreeReductionEnds N e).2 = .inr (.inr (π, i, b))) :
    (∃ x : DartPair N, e = .inr (.inl x) ∧ ((x.1.1 = π ∧ dartRank N x.1.2 = i ∧ b = true) ∨
      (x.1.2 = π.1 ∧ dartRank N x.1.1.1 = i ∧ b = false))) ∨ e = .inr (.inr (π, i, b)) ∨
      ∃ j : Fin (dartCount N), j.val = i.val + 1 ∧ e = .inr (.inr (π, j, b)) := by
  rcases e with e | x | ⟨σ, j, c⟩
  · simp [degreeReductionEnds, dartImage_ne_path] at he
  · left
    refine ⟨x, rfl, ?_⟩
    simp only [degreeReductionEnds, Sum.inr.injEq, Prod.mk.injEq] at he
    rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3.symm⟩
    · exact Or.inr ⟨congrArg Subtype.val h1, h2, h3.symm⟩
  · simp only [degreeReductionEnds, predecessor_eq_path_iff] at he
    rcases he with ⟨rfl, hj, rfl⟩ | h
    · exact Or.inr (Or.inr ⟨j, hj.symm, rfl⟩)
    · have := Sum.inr_injective (Sum.inr_injective h)
      right
      left
      rw [this]

theorem degreeReduction_degree_le_three (hleaf : N.HasLeafTerminals) (x : DegreeReductionVertex N) :
    (Finset.univ.filter fun e : DegreeReductionEdge N =>
      (degreeReductionEnds N e).1 = x ∨ (degreeReductionEnds N e).2 = x).card ≤ 3 := by
  rcases x with ⟨w, hw⟩ | π | ⟨π, i, b⟩
  · rw [degreeReduction_incident_terminal w hw, Finset.card_map]
    obtain ⟨j, rfl | rfl⟩ := hw
    · have h := (hleaf.2.2.2 j).1
      unfold IsLeaf at h
      omega
    · have h := (hleaf.2.2.2 j).2
      unfold IsLeaf at h
      omega
  · have h0 := dartCount_pos π.1
    refine (Finset.card_le_card (t := {(Sum.inl π.1.1 : DegreeReductionEdge N),
      Sum.inr (Sum.inr (π, ⟨0, h0⟩, true)), Sum.inr (Sum.inr (π, ⟨0, h0⟩, false))})
      ?_).trans Finset.card_le_three
    intro e he
    rw [Finset.mem_filter] at he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases e with e | y | ⟨σ, j, c⟩
    · have he' : dartImage N (e, true) = .inr (.inl π) ∨
          dartImage N (e, false) = .inr (.inl π) := he.2
      have : e = π.1.1 := by
        rcases he' with h | h <;> rw [dartImage_eq_nonterminal_iff] at h <;> rw [← h]
      left
      rw [this]
    · have he' := he.2
      simp [degreeReductionEnds] at he'
    · have he' : predecessor N σ j c = .inr (.inl π) ∨
          (Sum.inr (Sum.inr (σ, j, c)) : DegreeReductionVertex N) = .inr (.inl π) := he.2
      rcases he' with h | h
      · obtain ⟨hj, rfl⟩ := predecessor_eq_nonterminal_iff.mp h
        have : j = ⟨0, h0⟩ := Fin.ext hj
        subst this
        cases c <;> simp
      · simp at h
  · refine (Finset.card_le_card_of_injOn (t := Finset.univ) (pathEdgeIndex π i b)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans (by simp)
    intro e₁ he₁ e₂ he₂ hf
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    have hi : ∀ j : Fin (dartCount N), j.val = i.val + 1 → j ≠ i := by
      intro j hj h
      rw [h] at hj
      omega
    rcases incident_path he₁.2 with ⟨x₁, rfl, hx₁⟩ | rfl | ⟨j₁, hj₁, rfl⟩ <;>
      rcases incident_path he₂.2 with ⟨x₂, rfl, hx₂⟩ | rfl | ⟨j₂, hj₂, rfl⟩
    · refine congrArg (fun x => (Sum.inr (Sum.inl x) : DegreeReductionEdge N)) ?_
      rcases hx₁ with ⟨a₁, r₁, b₁⟩ | ⟨a₁, r₁, b₁⟩ <;>
        rcases hx₂ with ⟨a₂, r₂, b₂⟩ | ⟨a₂, r₂, b₂⟩
      · exact Subtype.ext (Prod.ext (a₁.trans a₂.symm) ((dartRank N).injective (r₁.trans r₂.symm)))
      · exact absurd (b₁.symm.trans b₂) (by decide)
      · exact absurd (b₁.symm.trans b₂) (by decide)
      · exact Subtype.ext (Prod.ext (Subtype.ext ((dartRank N).injective (r₁.trans r₂.symm)))
          (a₁.trans a₂.symm))
    · simp [pathEdgeIndex] at hf
    · simp [pathEdgeIndex, hi j₂ hj₂] at hf
    · simp [pathEdgeIndex] at hf
    · rfl
    · simp [pathEdgeIndex, hi j₂ hj₂] at hf
    · simp [pathEdgeIndex, hi j₁ hj₁] at hf
    · simp [pathEdgeIndex, hi j₁ hj₁] at hf
    · rw [Fin.ext (hj₁.trans hj₂.symm)]

end

end Network

end B0083
