module

public import B0028.Avoid
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0028
open Finset Submodule Module
noncomputable section

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

def spanOf (K : Type*) [Field K] [Module K V] (f : J → V) := span K (Set.range f)
def dim (K : Type*) [Field K] [Module K V] (f : J → V) : ℕ := finrank K (spanOf K f)

omit [FiniteDimensional K V] in
theorem mem_spanOf (f : J → V) (j : J) : f j ∈ spanOf K f :=
  subset_span (Set.mem_range_self j)

omit [FiniteDimensional K V] in
theorem mix_mem [Fintype J] (w : J → K) (f : J → V) : mix w f ∈ spanOf K f :=
  Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (mem_spanOf _ j))

theorem dim_mono {L : Type*} (f : J → V) (g : L → V)
    (h : ∀ j, ∃ l, f j = g l) : dim K f ≤ dim K g := by
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨l, e⟩ := h j
  rw [e]
  exact mem_spanOf (K := K) g l

variable (P : I → Submodule K V)

def others (s : Finset I) (i : I) := ⨆ j ∈ s, ⨆ (_ : j ≠ i), P j

theorem independent (s t : Finset I) (sub : t ⊆ s) (f : I → V)
    (own : ∀ i, f i ∈ P i) (live : ∀ i ∈ t, f i ∉ others P s i) :
    t.card ≤ dim K f := by
  classical
  have lin : LinearIndependent K (fun a : t => f a.val) := by
    apply linearIndependent_iff_notMem_span.mpr
    intro a contra
    apply live _ a.property
    apply (show span K ((fun i : t => f i.val) '' (Set.univ \ {a})) ≤ others P s a from ?_) contra
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have ne : i.val ≠ a.val := fun h => hi.2 (Subtype.ext h)
    exact (le_iSup_of_le i.val (le_iSup_of_le (sub i.property)
      (le_iSup_of_le ne le_rfl)) : P i ≤ others P s a) (own i)
  have size := finrank_span_eq_card lin
  rw [Fintype.card_coe] at size
  exact size.symm.le.trans (dim_mono (K := K) _ f (fun a => ⟨a.val, rfl⟩))

private theorem sum_bound (s : Finset I) (m : ℕ) (cap : ∀ i, finrank K (P i) ≤ m) :
    finrank K (⨆ i ∈ s, P i : Submodule K V) ≤ s.card*m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.iSup_insert, card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (cap i) ih)

theorem span_bound [Fintype I] (m b : ℕ) (cap : ∀ i, finrank K (P i) ≤ m)
    (hide : ∀ s : Finset I, (∀ i ∈ s, ¬ P i ≤ others P s i) → s.card ≤ b) :
    finrank K (⨆ i, P i : Submodule K V) ≤ b*m := by
  classical
  let eligible := univ.filter (fun s : Finset I => (⨆ i, P i) ≤ ⨆ i ∈ s, P i)
  have valid : univ ∈ eligible := by simp [eligible]; exact fun i => le_iSup P i
  obtain ⟨s, hs, minimal⟩ := exists_min_image eligible Finset.card ⟨_, valid⟩
  have all := (mem_filter.mp hs).2
  have essential (i : I) (hi : i ∈ s) (bad : P i ≤ others P s i) : False := by
    have keep : s.erase i ∈ eligible := by
      refine mem_filter.mpr ⟨mem_univ _, all.trans ?_⟩
      refine iSup_le fun j => iSup_le fun hj => ?_
      by_cases eq : j = i
      · subst j
        refine bad.trans (iSup_le fun k => iSup_le fun hk => iSup_le fun ne => ?_)
        exact le_iSup_of_le k (le_iSup_of_le (mem_erase.mpr ⟨ne, hk⟩) le_rfl)
      exact le_iSup_of_le j (le_iSup_of_le (mem_erase.mpr ⟨eq, hj⟩) le_rfl)
    exact (card_erase_lt_of_mem hi).not_ge (minimal _ keep)
  exact (Submodule.finrank_mono all).trans ((sum_bound P s m cap).trans
    (Nat.mul_le_mul_right _ (hide s essential)))

theorem flatten_bound {L : Type*} [Fintype I] (f : I → J → V) (g : L → V)
    (covers : ∀ l, ∃ i j, g l = f i j)
    (m b : ℕ) (cap : ∀ i, dim K (f i) ≤ m)
    (hide : ∀ s : Finset I, (∀ i ∈ s, ∃ j, f i j ∉ others (fun a => spanOf K (f a)) s i) →
      s.card ≤ b) :
    dim K g ≤ b*m := by
  apply le_trans _ (span_bound (fun a => spanOf K (f a)) m b cap ?_)
  · apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨l, rfl⟩
    obtain ⟨i, j, e⟩ := covers l
    rw [e]
    exact (le_iSup (fun a => spanOf K (f a)) i) (mem_spanOf _ _)
  · intro s live
    refine hide s fun i hi => ?_
    by_contra! h
    exact live i hi (span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h j))

end
end B0028
