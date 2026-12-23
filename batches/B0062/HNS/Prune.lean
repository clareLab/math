module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pruning a Kun piece to an expander core

`bdry σ A` counts the labelled edges leaving `A`, and `outEdges σ U X` those
going from `U` into `X \ U`.  If a piece `C` expands for every `E ⊆ C` with
`2 |E| ≤ |C|` (edges leaving `E` anywhere), and few edges leave `C` itself, then
removing a small set `V` leaves a core `C \ V` that expands using only edges
inside the core.
-/

@[expose] public section

namespace HNS

open Finset

variable {W ι : Type*} [Fintype ι] [DecidableEq W]

/-- The number of labelled edges leaving `A`. -/
def bdry (σ : ι → Equiv.Perm W) (A : Finset W) : ℕ :=
  ∑ i : ι, (A.filter fun x ↦ σ i x ∉ A).card

/-- The number of labelled edges from `U` into `X \ U`. -/
def outEdges (σ : ι → Equiv.Perm W) (U X : Finset W) : ℕ :=
  ∑ i : ι, (U.filter fun x ↦ σ i x ∈ X ∧ σ i x ∉ U).card

/-- Edges leaving `V ⊆ C` either stay in `C` or leave `C`. -/
theorem bdry_le_outEdges_add (σ : ι → Equiv.Perm W) {V C : Finset W} (hVC : V ⊆ C) :
    bdry σ V ≤ outEdges σ V C + bdry σ C := by
  unfold bdry outEdges
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hsub : (V.filter fun x ↦ σ i x ∉ V) ⊆
      (V.filter fun x ↦ σ i x ∈ C ∧ σ i x ∉ V) ∪ (C.filter fun x ↦ σ i x ∉ C) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hc : σ i x ∈ C
    · exact Or.inl ⟨hx.1, hc, hx.2⟩
    · exact Or.inr ⟨hVC hx.1, hc⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Edges out of a disjoint union, into the rest of `C`. -/
theorem outEdges_union_le (σ : ι → Equiv.Perm W) {V U C : Finset W}
    (_hU : U ⊆ C \ V) :
    outEdges σ (V ∪ U) C ≤ outEdges σ V C + outEdges σ U (C \ V) := by
  unfold outEdges
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hsub : ((V ∪ U).filter fun x ↦ σ i x ∈ C ∧ σ i x ∉ V ∪ U) ⊆
      (V.filter fun x ↦ σ i x ∈ C ∧ σ i x ∉ V) ∪
        (U.filter fun x ↦ σ i x ∈ C \ V ∧ σ i x ∉ U) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_union] at hx
    obtain ⟨hx1, hc, hn⟩ := hx
    rw [Finset.mem_union, not_or] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hx1 with hV | hU'
    · exact Or.inl ⟨hV, hc, hn.1⟩
    · exact Or.inr ⟨hU', Finset.mem_sdiff.mpr ⟨hc, hn.1⟩, hn.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- For one permutation, the edges entering `V` from `C \ V` are at most the edges
from `V` to `C \ V` plus the edges leaving `C`. -/
theorem card_in_le (τ : Equiv.Perm W) {V C : Finset W} (hVC : V ⊆ C) :
    ((C \ V).filter fun x ↦ τ x ∈ V).card ≤
      (V.filter fun x ↦ τ x ∈ C ∧ τ x ∉ V).card + (C.filter fun x ↦ τ x ∉ C).card := by
  -- |{x ∈ V : τ x ∈ V}| + |{x ∈ V : τ x ∉ V}| = |V|, and
  -- |{x ∈ V : τ x ∈ V}| + |{x ∈ C \ V : τ x ∈ V}| ≤ |V| by injectivity of τ.
  have h1 : (V.filter fun x ↦ τ x ∈ V).card + (V.filter fun x ↦ τ x ∉ V).card = V.card :=
    Finset.card_filter_add_card_filter_not (s := V) (fun x ↦ τ x ∈ V)
  have h2 : (V.filter fun x ↦ τ x ∈ V).card + ((C \ V).filter fun x ↦ τ x ∈ V).card ≤
      V.card := by
    have hdisj : Disjoint (V.filter fun x ↦ τ x ∈ V) ((C \ V).filter fun x ↦ τ x ∈ V) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx').1).2 (Finset.mem_filter.mp hx).1
    rw [← Finset.card_union_of_disjoint hdisj]
    have himg : ((V.filter fun x ↦ τ x ∈ V) ∪ ((C \ V).filter fun x ↦ τ x ∈ V)).image τ ⊆ V := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx
      rcases hx with h | h
      · exact h.2
      · exact h.2
    calc ((V.filter fun x ↦ τ x ∈ V) ∪ ((C \ V).filter fun x ↦ τ x ∈ V)).card
        = (((V.filter fun x ↦ τ x ∈ V) ∪ ((C \ V).filter fun x ↦ τ x ∈ V)).image τ).card :=
          (Finset.card_image_of_injective _ τ.injective).symm
      _ ≤ V.card := Finset.card_le_card himg
  have h3 : (V.filter fun x ↦ τ x ∉ V).card ≤
      (V.filter fun x ↦ τ x ∈ C ∧ τ x ∉ V).card + (C.filter fun x ↦ τ x ∉ C).card := by
    have hsub : (V.filter fun x ↦ τ x ∉ V) ⊆
        (V.filter fun x ↦ τ x ∈ C ∧ τ x ∉ V) ∪ (C.filter fun x ↦ τ x ∉ C) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hc : τ x ∈ C
      · exact Or.inl ⟨hx.1, hc, hx.2⟩
      · exact Or.inr ⟨hVC hx.1, hc⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Edges from the complement `C \ V` back into `V` are at most the edges from
`V` out, plus the edges leaving `C`. -/
theorem outEdges_sdiff_le (σ : ι → Equiv.Perm W) {V C : Finset W} (hVC : V ⊆ C) :
    outEdges σ (C \ V) C ≤ outEdges σ V C + bdry σ C := by
  unfold outEdges bdry
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hsub : ((C \ V).filter fun x ↦ σ i x ∈ C ∧ σ i x ∉ C \ V) ⊆
      ((C \ V).filter fun x ↦ σ i x ∈ V) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_contra hV
    exact hx.2.2 (Finset.mem_sdiff.mpr ⟨hx.2.1, hV⟩)
  exact (Finset.card_le_card hsub).trans (card_in_le (σ i) hVC)

/-- **Pruning.**  Let `C` expand at rate `γ` for subsets of at most half its size
(counting all edges leaving the subset), and let at most `γ |C| / 8` edges leave
`C`.  Then some `V ⊆ C` with `3 γ |V| ≤ 4 · bdry C` can be removed so that the
core `C \ V` expands at rate `γ / 4` using only the edges inside the core. -/
theorem exists_pruned_core (σ : ι → Equiv.Perm W) (C : Finset W) {γ : ℝ} (hγ : 0 < γ)
    (hexp : ∀ E : Finset W, E ⊆ C → 2 * E.card ≤ C.card → γ * E.card ≤ bdry σ E)
    (hm : 8 * (bdry σ C : ℝ) ≤ γ * C.card) :
    ∃ V : Finset W, V ⊆ C ∧ 3 * γ * V.card ≤ 4 * (bdry σ C : ℝ) ∧
      4 * (outEdges σ V C : ℝ) ≤ γ * V.card ∧
      ∀ U : Finset W, U ⊆ C \ V → 2 * U.card ≤ (C \ V).card →
        γ * U.card ≤ 4 * (outEdges σ U (C \ V) : ℝ) := by
  classical
  let good : Finset W → Prop := fun V ↦
    2 * V.card ≤ C.card ∧ 4 * (outEdges σ V C : ℝ) ≤ γ * V.card
  have hne : (C.powerset.filter good).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset C, by simp, ?_⟩
    simp [outEdges]
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hV
  obtain ⟨hVC, hV2, hVout⟩ := hV
  -- the size bound for any good set
  have hsize : ∀ V' : Finset W, V' ⊆ C → 2 * V'.card ≤ C.card →
      4 * (outEdges σ V' C : ℝ) ≤ γ * V'.card → 3 * γ * V'.card ≤ 4 * (bdry σ C : ℝ) := by
    intro V' hV'C hV'2 hV'out
    have h1 := hexp V' hV'C hV'2
    have h2 : (bdry σ V' : ℝ) ≤ outEdges σ V' C + bdry σ C := by
      exact_mod_cast bdry_le_outEdges_add σ hV'C
    linarith
  refine ⟨V, hVC, hsize V hVC hV2 hVout, hVout, ?_⟩
  intro U hU hU2
  by_contra hcon
  rw [not_le] at hcon
  have hUC : U ⊆ C := hU.trans Finset.sdiff_subset
  have hdisj : Disjoint V U := by
    rw [Finset.disjoint_left]
    intro x hxV hxU
    exact (Finset.mem_sdiff.mp (hU hxU)).2 hxV
  have hcard : (V ∪ U).card = V.card + U.card := Finset.card_union_of_disjoint hdisj
  have hV'C : V ∪ U ⊆ C := Finset.union_subset hVC hUC
  have hout : (outEdges σ (V ∪ U) C : ℝ) ≤ outEdges σ V C + outEdges σ U (C \ V) := by
    exact_mod_cast outEdges_union_le σ hU
  have hout' : 4 * (outEdges σ (V ∪ U) C : ℝ) < γ * (V ∪ U).card := by
    rw [hcard]
    push_cast
    linarith
  have hUpos : 0 < U.card := by
    by_contra h0
    have : U.card = 0 := by omega
    rw [this] at hcon
    have h4 : (0 : ℝ) ≤ 4 * (outEdges σ U (C \ V) : ℝ) := by positivity
    simp at hcon
    linarith
  by_cases hhalf : 2 * (V ∪ U).card ≤ C.card
  · -- a larger good set contradicts maximality
    have hmem : V ∪ U ∈ C.powerset.filter good := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hV'C, hhalf, hout'.le⟩
    have := hmax (V ∪ U) hmem
    omega
  · -- the union is more than half of `C`: use expansion of its complement
    rw [not_le] at hhalf
    have hE : 2 * (C \ (V ∪ U)).card ≤ C.card := by
      have := Finset.card_sdiff_add_card_eq_card hV'C
      omega
    have hEexp := hexp (C \ (V ∪ U)) Finset.sdiff_subset hE
    have hEb : (bdry σ (C \ (V ∪ U)) : ℝ) ≤ outEdges σ (C \ (V ∪ U)) C + bdry σ C := by
      exact_mod_cast bdry_le_outEdges_add σ (Finset.sdiff_subset (s := C) (t := V ∪ U))
    have hEin : (outEdges σ (C \ (V ∪ U)) C : ℝ) ≤ outEdges σ (V ∪ U) C + bdry σ C := by
      exact_mod_cast outEdges_sdiff_le σ hV'C
    have hEcard : ((C \ (V ∪ U)).card : ℝ) = C.card - (V ∪ U).card := by
      have := Finset.card_sdiff_add_card_eq_card hV'C
      have h' : ((C \ (V ∪ U)).card : ℝ) + ((V ∪ U).card : ℝ) = C.card := by exact_mod_cast this
      linarith
    have hVsize := hsize V hVC hV2 hVout
    have hCV : ((C \ V).card : ℝ) = C.card - V.card := by
      have := Finset.card_sdiff_add_card_eq_card hVC
      have h' : ((C \ V).card : ℝ) + (V.card : ℝ) = C.card := by exact_mod_cast this
      linarith
    have hU2' : 2 * (U.card : ℝ) ≤ (C \ V).card := by exact_mod_cast hU2
    have hcard' : ((V ∪ U).card : ℝ) = V.card + U.card := by exact_mod_cast hcard
    have hm0 : (0 : ℝ) ≤ bdry σ C := by positivity
    have hC0 : (0 : ℝ) ≤ C.card := by positivity
    have hVc0 : (0 : ℝ) ≤ V.card := by positivity
    -- γ (|C| - |V'|) ≤ out(V') + 2m < γ |V'| / 4 + 2m, and |V'| ≤ |C|/2 + |V|/2
    have e1 : γ * ((C \ (V ∪ U)).card : ℝ) = γ * C.card - γ * (V ∪ U).card := by
      rw [hEcard]
      ring
    have e2 : γ * ((V ∪ U).card : ℝ) = γ * V.card + γ * U.card := by
      rw [hcard']
      ring
    have e3 : 2 * (γ * (U.card : ℝ)) ≤ γ * C.card - γ * V.card := by
      have h := mul_le_mul_of_nonneg_left (hU2'.trans_eq hCV) hγ.le
      linarith
    have e4 : (0 : ℝ) ≤ γ * C.card := mul_nonneg hγ.le hC0
    linarith

end HNS
