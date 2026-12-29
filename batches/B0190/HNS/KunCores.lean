module

public import HNS.Cores
public import NonSoficSlice

/-!
# Expander cores of a sofic approximation of a Kazhdan group

The partition theorem of the OpenAI development (Kun's theorem in partition form)
gives, for a sofic approximation of a group with a Kazhdan pair, partitions into
pieces that expand at a uniform rate with total boundary `o(size)`.  Combined
with `exists_cores`, every stage gets cores that expand through their internal
edges, cover all but `o(size)` points and have total boundary `o(size)`.
-/

@[expose] public section

namespace HNS

open Filter Topology Finset

/-- The boundary of the OpenAI development is the boundary used here. -/
theorem boundary_eq_bdry {V ι : Type*} [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (A : Finset V) : SoficGroups.boundary σ A = bdry σ A := rfl

/-- **Cores of a sofic approximation of a Kazhdan group.** -/
theorem exists_kun_cores {G : Type} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G) (P : SoficGroups.KazhdanPair.{0, 0} G)
    (S : Finset G) (hone : 1 ∈ S) (hcover : P.generators ⊆ S)
    (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (γ : ℝ)
      (Q : (n : ℕ) → Finpartition (Finset.univ : Finset (Fin (A.model n).size)))
      (K : (n : ℕ) → Finset (Fin (A.model n).size) → Finset (Fin (A.model n).size)),
      0 < γ ∧
      (∀ n, ∀ C ∈ (Q n).parts, K n C ⊆ C) ∧
      (∀ n, ∀ C ∈ (Q n).parts, ∀ U : Finset (Fin (A.model n).size), U ⊆ K n C →
        2 * U.card ≤ (K n C).card →
          γ * U.card ≤
            4 * (outEdges (fun i : ↥S ↦ (A.model n).action (i : G)) U (K n C) : ℝ)) ∧
      Tendsto (fun n ↦ (∑ C ∈ (Q n).parts, ((C.card : ℝ) - (K n C).card)) /
        (A.model n).size) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (∑ C ∈ (Q n).parts,
        (bdry (fun i : ↥S ↦ (A.model n).action (i : G)) (K n C) : ℝ)) /
          (A.model n).size) atTop (𝓝 0) := by
  obtain ⟨γ, Q, hγ, hexp, htend⟩ :=
    SoficGroups.KunSourceUnconditionalFullDecomposition.exists_source_full_finpartition_sequence_of_kazhdan
      A P S hone hcover hsymm hgen
  have hcores : ∀ n, ∃ K : Finset (Fin (A.model n).size) → Finset (Fin (A.model n).size),
      (∀ C ∈ (Q n).parts, K C ⊆ C) ∧
      (∀ C ∈ (Q n).parts, ∀ U : Finset (Fin (A.model n).size), U ⊆ K C →
        2 * U.card ≤ (K C).card →
          γ * U.card ≤ 4 * (outEdges (fun i : ↥S ↦ (A.model n).action (i : G)) U (K C) : ℝ)) ∧
      γ * ∑ C ∈ (Q n).parts, ((C.card : ℝ) - (K C).card) ≤
        10 * ∑ C ∈ (Q n).parts, (bdry (fun i : ↥S ↦ (A.model n).action (i : G)) C : ℝ) ∧
      ∑ C ∈ (Q n).parts, (bdry (fun i : ↥S ↦ (A.model n).action (i : G)) (K C) : ℝ) ≤
        3 * ∑ C ∈ (Q n).parts, (bdry (fun i : ↥S ↦ (A.model n).action (i : G)) C : ℝ) := by
    intro n
    exact exists_cores (fun i : ↥S ↦ (A.model n).action (i : G)) (Q n) hγ
      (fun C hC E hE h2 ↦ hexp n C hC E hE h2)
  choose K hK1 hK2 hK3 hK4 using hcores
  have hsize : ∀ n, (0 : ℝ) < (A.model n).size := fun n ↦ by
    exact_mod_cast (A.model n).size_pos
  refine ⟨γ, Q, K, hγ, hK1, hK2, ?_, ?_⟩
  · -- the loss is at most (10 / γ) times the total boundary
    have hlim := htend.const_mul (10 / γ)
    rw [mul_zero] at hlim
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hlim
    · apply div_nonneg _ (hsize n).le
      apply Finset.sum_nonneg
      intro C hC
      have : ((K n C).card : ℝ) ≤ C.card := by
        exact_mod_cast Finset.card_le_card (hK1 n C hC)
      linarith
    · have h := hK3 n
      rw [div_mul_div_comm, div_le_div_iff₀ (hsize n) (mul_pos hγ (hsize n))]
      have hs := (hsize n).le
      have hb : (∑ C ∈ (Q n).parts,
          (SoficGroups.boundary (fun i : ↥S ↦ (A.model n).action (i : G)) C : ℝ)) =
          ∑ C ∈ (Q n).parts, (bdry (fun i : ↥S ↦ (A.model n).action (i : G)) C : ℝ) := rfl
      rw [hb]
      nlinarith [mul_le_mul_of_nonneg_right h hs]
  · have hlim := htend.const_mul 3
    rw [mul_zero] at hlim
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hlim
    · apply div_nonneg _ (hsize n).le
      apply Finset.sum_nonneg
      intro C _
      positivity
    · have h := hK4 n
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right (hsize n)]
      exact h

end HNS
