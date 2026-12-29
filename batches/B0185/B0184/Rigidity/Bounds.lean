module

public import B0184.Rigidity.Rates

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B} {m : ℕ}
variable (r : Extension (power P (m + 1))) {K : A × B → V → ℝ} {κ : ℝ}

def labelError (K : A × B → V → ℝ) (E : r.Ω → ℕ) (L : A × B → V → ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ ω, blockLaw r K ω * ∑ w, |posterior (blockLaw r K) (fun ω => ω.2 i)
    (fun ω => (E ω.1, rest i ω.2)) ω w - L (source r ω.1 i) w|

omit [Fintype A] [Fintype B] [Fintype V] in
theorem blockLaw_pos_fst {ω : r.Ω × (Fin (m + 1) → V)} (h : 0 < blockLaw r K ω) :
    0 < r.μ ω.1 := by
  by_contra hc
  have h0 : r.μ ω.1 = 0 := le_antisymm (not_lt.mp hc) (r.isLaw.1 _)
  simp [blockLaw, attach, h0] at h

theorem law_source_pos (hP : IsLaw P) (hK : IsChannel K) {i : Fin (m + 1)} {z : A × B}
    (h : 0 < law (blockLaw r K) (fun ω => source r ω.1 i) z) : 0 < P z := by
  have hz : z ∈ supportImage (blockLaw r K) (fun ω => source r ω.1 i) := by
    by_contra hc
    rw [law_eq_zero_of_notMem (isLaw_blockLaw r hK).1 hc] at h
    exact lt_irrefl _ h
  obtain ⟨ω, hω, rfl⟩ := mem_supportImage.mp hz
  exact source_pos r hP (blockLaw_pos_fst r hω) i

theorem coordinate_bound (hP : IsLaw P) (h : FullChannel P K κ) (b₀ : (A × B) × V)
    (E : r.Ω → ℕ) (i : Fin (m + 1)) :
    labelError r K E (labelVector K (rowChannel P K) (columnChannel P K)) i ≤
      2 / κ * (2 * √(condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 i) (fun ω => r.Y ω.1 i)
          (fun ω => (E ω.1, ω.2)) / 2) +
        2 * √(localInfo r Prod.fst E (fun _ => K) i / 2) +
        2 * √(localInfo r Prod.snd E (fun _ => K) i / 2)) := by
  have hν := isLaw_blockLaw r h.channel
  have hrow := h.rowData hP
  have hcol := h.columnData hP
  have c := coordinate_estimate (fun ω => (E ω.1, rest i ω.2)) (fun ω => source r ω.1 i)
    (fun ω => ω.2 i) hν (coord_markov r h.channel E i b₀.2) h.channel h.pos
    (fun z hz w => h.lower z w (law_source_pos r hP h.channel hz)) (rowChannel P K)
    (columnChannel P K) (fun x w => (hrow.side x).1 w)
    (fun x w => by
      rw [← (hrow.side x).2]
      exact single_le_sum (fun j _ => (hrow.side x).1 j) (mem_univ w))
    (fun y w => (hcol.side y).1 w)
    (fun z hz => label_normalizer hP h (law_source_pos r hP h.channel hz))
    (fun ω hω w => row_posterior r hP h i hω w) (fun ω hω w => column_posterior r hP h i hω w)
  have e : condMutualInfo (blockLaw r K) (fun ω => (source r ω.1 i).1)
      (fun ω => (source r ω.1 i).2) (fun ω => ((E ω.1, rest i ω.2), ω.2 i)) =
      condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 i) (fun ω => r.Y ω.1 i)
        (fun ω => (E ω.1, ω.2)) :=
    condMutualInfo_congr hν _ _ fun ω ω' _ _ => by
      simp only [Prod.mk.injEq]
      rw [eq_iff_rest i ω.2 ω'.2, Prod.mk.injEq]
      tauto
  rw [e] at c
  exact c

theorem label_block (hP : IsLaw P) (hK : IsChannel K) (C D : r.Ω → ℕ) (lab : A × B → A × B) :
    (m + 1 : ℕ) * condEntropy (channelWeight P K) (fun p => lab p.1) (fun p => p.2) ≤
      ∑ i, condEntropy (blockLaw r K) (fun ω => lab (source r ω.1 i))
          (fun ω => (C ω.1, rest i ω.2)) +
        ∑ i, condEntropy (blockLaw r K) (fun ω => lab (source r ω.1 i))
          (fun ω => (D ω.1, rest i ω.2)) + blockGap r K C D := by
  have hν := isLaw_blockLaw r hK
  have h1 := condEntropy_le_two_records hν (fun ω i => lab (source r ω.1 i)) (fun ω => ω.2)
    (fun ω => C ω.1) (fun ω => D ω.1)
  have hr : ∀ F : r.Ω → ℕ, ∀ i : Fin (m + 1),
      IsFnOf (blockLaw r K) (fun ω => (F ω.1, rest i ω.2)) (fun ω => (F ω.1, ω.2)) :=
    fun F i ω ω' _ _ e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1, congrArg (rest i) e.2⟩
  have h2 := (Extraction.conditional_tuple hν (fun ω i => lab (source r ω.1 i))
    (fun ω => (C ω.1, ω.2))).trans (sum_le_sum fun i _ => condEntropy_mono hν _ (hr C i))
  have h3 := (Extraction.conditional_tuple hν (fun ω i => lab (source r ω.1 i))
    (fun ω => (D ω.1, ω.2))).trans (sum_le_sum fun i _ => condEntropy_mono hν _ (hr D i))
  have ht := block_terms r hP hK C D
  have n1 := condMutualInfo_nonneg hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
    (fun ω => (ω.2, C ω.1))
  have n2 := condMutualInfo_nonneg hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
    (fun ω => (ω.2, D ω.1))
  have n4 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => (r.X ω.1, r.Y ω.1))
    (fun ω => (C ω.1, D ω.1))
  have n5 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.X ω.1)
  have n6 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.Y ω.1)
  have n7 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.X ω.1)
  have n8 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.Y ω.1)
  have e1 : entropy (blockLaw r K) (fun ω => (fun i => lab (source r ω.1 i), ω.2)) =
      (m + 1 : ℕ) * entropy (channelWeight P K) (fun p => (lab p.1, p.2)) :=
    (entropy_pair_fun hν.1 _ _).trans (entropy_blockLaw_coord r hP hK (fun p => (lab p.1, p.2)))
  have e2 : entropy (blockLaw r K) (fun ω => ω.2) =
      (m + 1 : ℕ) * entropy (channelWeight P K) (fun p => p.2) :=
    entropy_blockLaw_coord r hP hK (fun p => p.2)
  have e3 : condEntropy (blockLaw r K) (fun ω i => lab (source r ω.1 i)) (fun ω => ω.2) =
      (m + 1 : ℕ) * condEntropy (channelWeight P K) (fun p => lab p.1) (fun p => p.2) := by
    unfold condEntropy
    rw [e1, e2]
    ring
  rw [← e3]
  linarith

theorem info_block (hP : IsLaw P) (hK : IsChannel K) (C D : r.Ω → ℕ) :
    (m + 1 : ℕ) * mutualInfo (channelWeight P K) (fun p => p.2) (fun p => p.1) ≤
      ∑ i, mutualInfo (blockLaw r K) (fun ω => ω.2 i) (fun ω => (C ω.1, rest i ω.2)) +
        ∑ i, mutualInfo (blockLaw r K) (fun ω => ω.2 i) (fun ω => (D ω.1, rest i ω.2)) +
        2 * blockGap r K C D := by
  have hν := isLaw_blockLaw r hK
  have h1 := mutualInfo_le_records hν (fun ω => ω.2) (fun ω => source r ω.1)
    (fun ω => C ω.1) (fun ω => D ω.1)
  have hcw := isLaw_channelWeight hP hK
  have hWi : ∀ i, entropy (blockLaw r K) (fun ω => ω.2 i) =
      entropy (channelWeight P K) (fun p => p.2) := fun i =>
    entropy_eq_of_law_eq hν.1 hcw.1 _ _ fun x => coord_law r hP hK i (fun p => p.2) x
  have e2 : entropy (blockLaw r K) (fun ω => ω.2) =
      (m + 1 : ℕ) * entropy (channelWeight P K) (fun p => p.2) :=
    entropy_blockLaw_coord r hP hK (fun p => p.2)
  have hW : entropy (blockLaw r K) (fun ω => ω.2) =
      ∑ i, entropy (blockLaw r K) (fun ω => ω.2 i) := by
    rw [e2]
    simp only [hWi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := mutualInfo_coords hν (fun ω => ω.2) (fun ω => C ω.1) hW
  have h3 := mutualInfo_coords hν (fun ω => ω.2) (fun ω => D ω.1) hW
  have ht := block_terms r hP hK C D
  have n1 := condMutualInfo_nonneg hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
    (fun ω => (ω.2, C ω.1))
  have n2 := condMutualInfo_nonneg hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
    (fun ω => (ω.2, D ω.1))
  have n3 := condMutualInfo_nonneg hν (fun ω => C ω.1) (fun ω => D ω.1) (fun ω => ω.2)
  have n4 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => (r.X ω.1, r.Y ω.1))
    (fun ω => (C ω.1, D ω.1))
  have n5 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.X ω.1)
  have n6 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.Y ω.1)
  have n7 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.X ω.1)
  have n8 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.Y ω.1)
  have e4 : condMutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => source r ω.1)
      (fun ω => (C ω.1, D ω.1)) = condMutualInfo (blockLaw r K) (fun ω => ω.2)
        (fun ω => (r.X ω.1, r.Y ω.1)) (fun ω => (C ω.1, D ω.1)) :=
    condMutualInfo_congr_right hν.1 _ _ fun ω ω' _ _ => by
      simp only [source, Prod.mk.injEq, funext_iff, forall_and]
  have e5 : mutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => source r ω.1) =
      (m + 1 : ℕ) * mutualInfo (channelWeight P K) (fun p => p.2) (fun p => p.1) := by
    have f1 : entropy (blockLaw r K) (fun ω => (ω.2, source r ω.1)) =
        (m + 1 : ℕ) * entropy (channelWeight P K) (fun p => (p.2, p.1)) :=
      (entropy_pair_fun hν.1 _ _).trans (entropy_blockLaw_coord r hP hK (fun p => (p.2, p.1)))
    have f2 : entropy (blockLaw r K) (fun ω => source r ω.1) =
        (m + 1 : ℕ) * entropy (channelWeight P K) (fun p => p.1) :=
      entropy_blockLaw_coord r hP hK (fun p => p.1)
    unfold mutualInfo
    rw [e2, f1, f2]
    ring
  rw [e4, e5] at h1
  linarith

end B0184
