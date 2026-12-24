module

public import B0081.Burnside.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Coset.Card

@[expose] public noncomputable section

namespace B0081

open MulAction Polynomial Finset Pointwise

open scoped Classical

variable {Γ : Type*} [Group Γ] {S : Type*} [MulAction Γ S] [Fintype S]

def orbitFinset (K : Subgroup Γ) (s : S) : Finset S := univ.filter (· ∈ orbit K s)

theorem mem_orbitFinset {K : Subgroup Γ} {s t : S} : t ∈ orbitFinset K s ↔ t ∈ orbit K s := by
  simp [orbitFinset]

theorem self_mem_orbitFinset (K : Subgroup Γ) (s : S) : s ∈ orbitFinset K s :=
  mem_orbitFinset.mpr (mem_orbit_self s)

theorem orbitFinset_eq {K : Subgroup Γ} {s t : S} (h : t ∈ orbitFinset K s) :
    orbitFinset K t = orbitFinset K s := by
  ext x
  simp only [mem_orbitFinset]
  rw [orbit_eq_iff.mpr (mem_orbitFinset.mp h)]

def IsStable (K : Subgroup Γ) (U : Finset S) : Prop := ∀ g ∈ K, ∀ s ∈ U, g • s ∈ U

omit [Fintype S] in
theorem smul_finset_eq_of_isStable {K : Subgroup Γ} {W : Finset S} (hW : IsStable K W) {g : Γ}
    (hg : g ∈ K) : g • W = W := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_smul_finset.mp ht
    exact hW g hg s hs
  · rw [card_smul_finset]

omit [Fintype S] in
theorem le_stabilizer_iff_isStable (K : Subgroup Γ) (W : Finset S) :
    K ≤ stabilizer Γ W ↔ IsStable K W := by
  constructor
  · intro h g hg s hs
    have : g • W = W := h hg
    rw [← this]
    exact smul_mem_smul_finset hs
  · intro h g hg
    exact smul_finset_eq_of_isStable h hg

theorem isStable_compl {K : Subgroup Γ} {U : Finset S} (hU : IsStable K U) : IsStable K Uᶜ := by
  intro g hg s hs
  rw [mem_compl] at hs ⊢
  intro h
  apply hs
  have := hU g⁻¹ (K.inv_mem hg) _ h
  rwa [inv_smul_smul] at this

omit [Fintype S] in
theorem isStable_sdiff {K : Subgroup Γ} {U V : Finset S} (hU : IsStable K U) (hV : IsStable K V) :
    IsStable K (U \ V) := by
  intro g hg s hs
  rw [mem_sdiff] at hs ⊢
  refine ⟨hU g hg s hs.1, fun h ↦ hs.2 ?_⟩
  have := hV g⁻¹ (K.inv_mem hg) _ h
  rwa [inv_smul_smul] at this

theorem orbitFinset_subset {K : Subgroup Γ} {U : Finset S} (hU : IsStable K U) {s : S}
    (hs : s ∈ U) : orbitFinset K s ⊆ U := by
  intro t ht
  obtain ⟨g, rfl⟩ := mem_orbitFinset.mp ht
  exact hU g g.2 s hs

theorem biUnion_image_orbitFinset {K : Subgroup Γ} {U : Finset S} (hU : IsStable K U) :
    (U.image (orbitFinset K)).biUnion id = U := by
  ext t
  simp only [mem_biUnion, mem_image, id]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, ht⟩
    exact orbitFinset_subset hU hs ht
  · intro ht
    exact ⟨_, ⟨t, ht, rfl⟩, self_mem_orbitFinset K t⟩

theorem disjoint_orbitFinset {K : Subgroup Γ} {s t : S} (h : orbitFinset K s ≠ orbitFinset K t) :
    Disjoint (orbitFinset K s) (orbitFinset K t) := by
  rw [Finset.disjoint_left]
  intro x hs ht
  exact h ((orbitFinset_eq hs).symm.trans (orbitFinset_eq ht))

theorem card_eq_sum_card_orbitFinset {K : Subgroup Γ} {U : Finset S} (hU : IsStable K U) :
    U.card = ∑ O ∈ U.image (orbitFinset K), O.card := by
  conv_lhs => rw [← biUnion_image_orbitFinset hU]
  rw [card_biUnion]
  · rfl
  · intro O hO O' hO' hne
    obtain ⟨s, -, rfl⟩ := mem_image.mp hO
    obtain ⟨t, -, rfl⟩ := mem_image.mp hO'
    exact disjoint_orbitFinset hne

def orbitPolynomial (K : Subgroup Γ) (U : Finset S) : ℤ[X] :=
  ∏ O ∈ U.image (orbitFinset K), (X ^ O.card - 1)

theorem orbitPolynomial_empty (K : Subgroup Γ) : orbitPolynomial K (∅ : Finset S) = 1 := by
  simp [orbitPolynomial]

theorem image_orbitFinset_biUnion {K : Subgroup Γ} {U : Finset S}
    {A : Finset (Finset S)} (hA : A ⊆ U.image (orbitFinset K)) :
    (A.biUnion id).image (orbitFinset K) = A := by
  ext O
  simp only [mem_image, mem_biUnion, id]
  constructor
  · rintro ⟨t, ⟨O', hO', ht⟩, rfl⟩
    obtain ⟨s, -, rfl⟩ := mem_image.mp (hA hO')
    rwa [orbitFinset_eq ht]
  · intro hO
    obtain ⟨s, -, rfl⟩ := mem_image.mp (hA hO)
    exact ⟨s, ⟨_, hO, self_mem_orbitFinset K s⟩, rfl⟩

theorem pow_card_eq_sum_orbitPolynomial (K : Subgroup Γ) {U : Finset S} (hU : IsStable K U) :
    (X : ℤ[X]) ^ U.card =
      ∑ V ∈ U.powerset.filter (IsStable K), orbitPolynomial K (U \ V) := by
  set 𝒪 := U.image (orbitFinset K)
  have h1 : (X : ℤ[X]) ^ U.card = ∑ A ∈ 𝒪.powerset, ∏ O ∈ A, (X ^ O.card - 1) := by
    rw [card_eq_sum_card_orbitFinset hU, ← prod_pow_eq_pow_sum]
    have : ∀ O ∈ 𝒪, (X : ℤ[X]) ^ O.card = (X ^ O.card - 1) + 1 := fun _ _ ↦ by ring
    rw [prod_congr rfl this, prod_add]
    simp
  rw [h1]
  symm
  refine sum_nbij' (fun V ↦ (U \ V).image (orbitFinset K)) (fun A ↦ U \ A.biUnion id) ?_ ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro V _
    simp only [mem_powerset]
    exact image_subset_image sdiff_subset
  · intro A hA
    simp only [mem_powerset] at hA
    simp only [mem_filter, mem_powerset]
    refine ⟨sdiff_subset, fun g hg s hs ↦ ?_⟩
    rw [mem_sdiff] at hs ⊢
    refine ⟨hU g hg s hs.1, fun h ↦ hs.2 ?_⟩
    simp only [mem_biUnion, id] at h ⊢
    obtain ⟨O, hO, hgs⟩ := h
    refine ⟨O, hO, ?_⟩
    obtain ⟨t, -, rfl⟩ := mem_image.mp (hA hO)
    rw [← orbitFinset_eq hgs]
    exact mem_orbitFinset.mpr ⟨⟨g⁻¹, K.inv_mem hg⟩, inv_smul_smul g s⟩
  · intro V hV
    simp only [mem_filter, mem_powerset] at hV
    have hst := isStable_sdiff hU hV.2
    rw [biUnion_image_orbitFinset hst, Finset.sdiff_sdiff_eq_self hV.1]
  · intro A hA
    simp only [mem_powerset] at hA
    have hsub : A.biUnion id ⊆ U := by
      intro t ht
      simp only [mem_biUnion, id] at ht
      obtain ⟨O, hO, ht⟩ := ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp (hA hO)
      exact orbitFinset_subset hU hs ht
    rw [Finset.sdiff_sdiff_eq_self hsub, image_orbitFinset_biUnion hA]

omit [Fintype S] in
theorem mem_orbit_conj_iff (K : Subgroup Γ) (h : Γ) (s t : S) :
    t ∈ orbit (MulAut.conj h • K : Subgroup Γ) (h • s) ↔ h⁻¹ • t ∈ orbit K s := by
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hg
    refine ⟨⟨_, hg⟩, ?_⟩
    change (MulAut.conj h)⁻¹ g • s = h⁻¹ • (g • h • s)
    rw [MulAut.inv_def, MulAut.conj_symm_apply, mul_smul, mul_smul]
  · rintro ⟨⟨g, hg⟩, hgs⟩
    refine ⟨⟨MulAut.conj h g, Subgroup.smul_mem_pointwise_smul _ _ _ hg⟩, ?_⟩
    change (h * g * h⁻¹) • h • s = t
    rw [mul_smul, mul_smul, inv_smul_smul]
    change g • s = h⁻¹ • t at hgs
    rw [hgs, smul_inv_smul]

theorem orbitFinset_conj (K : Subgroup Γ) (h : Γ) (s : S) :
    orbitFinset (MulAut.conj h • K) (h • s) = (orbitFinset K s).image (h • · : S → S) := by
  ext t
  rw [mem_orbitFinset, mem_orbit_conj_iff, mem_image]
  constructor
  · intro ht
    exact ⟨h⁻¹ • t, mem_orbitFinset.mpr ht, smul_inv_smul h t⟩
  · rintro ⟨x, hx, rfl⟩
    rw [inv_smul_smul]
    exact mem_orbitFinset.mp hx

theorem orbitPolynomial_conj (K : Subgroup Γ) (h : Γ) (U : Finset S) :
    orbitPolynomial (MulAut.conj h • K) (U.image (h • · : S → S)) = orbitPolynomial K U := by
  unfold orbitPolynomial
  rw [image_image]
  have : (orbitFinset (MulAut.conj h • K) ∘ (h • · : S → S)) = (fun O ↦ O.image (h • · : S → S)) ∘
      orbitFinset K := by
    funext s
    exact orbitFinset_conj K h s
  rw [this, ← image_image, prod_image]
  · refine prod_congr rfl fun O _ ↦ ?_
    rw [card_image_of_injective _ (MulAction.injective h)]
  · intro O _ O' _ hO
    exact image_injective (MulAction.injective h) hO

end B0081
