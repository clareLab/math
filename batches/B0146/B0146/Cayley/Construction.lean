module

public import B0080.Rank.Quotient
public import B0146.Heisenberg.Group
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0146

open MonoidAlgebra

noncomputable section

theorem eq_one_of_ne_zero_zmod_two {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

theorem sum_support_single {H : Type*} (x : MonoidAlgebra (ZMod 2) H) :
    ∑ s ∈ x.coeff.support, single s (1 : ZMod 2) = x := by
  apply MonoidAlgebra.coeff_injective
  rw [coeff_sum]
  conv_rhs => rw [← Finsupp.sum_single x.coeff]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [coeff_single, eq_one_of_ne_zero_zmod_two (Finsupp.mem_support_iff.mp hs)]

theorem sum_support_single_map {H H' : Type*} (f : H → H') (x : MonoidAlgebra (ZMod 2) H) :
    ∑ s ∈ x.coeff.support, single (f s) (1 : ZMod 2) = mapDomain f x := by
  conv_rhs => rw [← sum_support_single x]
  rw [B0080.mapDomain_finsetSum]
  simp only [mapDomain_single]

theorem coeff_mapDomain_pair {k G P : Type*} [Field k] [DecidableEq P] (c : MonoidAlgebra k G)
    (π' : P) (g : G) (π : P) :
    (mapDomain (fun g => (g, π')) c).coeff (g, π) = if π' = π then c.coeff g else 0 := by
  rw [B0080.coeff_mapDomain]
  by_cases h : π' = π
  · subst h
    simp only [ite_true]
    exact Finsupp.mapDomain_apply_of_injective
      (fun _ _ h => (Prod.mk.inj h).1 : Function.Injective fun g : G => (g, π')) c.coeff g
  · simp only [h, ite_false]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨g', hg'⟩
    exact h (Prod.mk.inj hg').2

variable {G : Type*} [Group G] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J]

def pairingElement (C : Matrix I J (MonoidAlgebra (ZMod 2) G)) :
    MonoidAlgebra (ZMod 2) (G × TensorHeisenbergGroup I J) :=
  ∑ π : TensorHeisenbergGroup I J, ∑ i, ∑ j, π.z i j • mapDomain (fun g => (g, π)) (C i j)

def cayleyElement (C : Matrix I J (MonoidAlgebra (ZMod 2) G)) (T : Finset G) :
    MonoidAlgebra (ZMod 2) (G × TensorHeisenbergGroup I J) :=
  pairingElement C + mapDomain (·⁻¹) (pairingElement C) +
    ∑ t ∈ T, ∑ π : TensorHeisenbergGroup I J, single (t, π) 1

def cayleyGeneratingSet (C : Matrix I J (MonoidAlgebra (ZMod 2) G)) (T : Finset G) :
    Finset (G × TensorHeisenbergGroup I J) :=
  (cayleyElement C T).coeff.support

open Classical in
def entrySupport (C : Matrix I J (MonoidAlgebra (ZMod 2) G)) : Finset G :=
  Finset.univ.biUnion fun p : I × J => (C p.1 p.2).coeff.support

variable (C : Matrix I J (MonoidAlgebra (ZMod 2) G)) (T : Finset G)

theorem coeff_pairingElement (g : G) (π : TensorHeisenbergGroup I J) :
    (pairingElement C).coeff (g, π) = ∑ i, ∑ j, π.z i j * (C i j).coeff g := by
  simp only [pairingElement, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply,
    coeff_mapDomain_pair, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single π]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Group G] in
open Classical in
theorem coeff_sum_single_prod (g : G) (π : TensorHeisenbergGroup I J) :
    (∑ t ∈ T, ∑ π' : TensorHeisenbergGroup I J, single (t, π') (1 : ZMod 2)).coeff (g, π) =
      if g ∈ T then 1 else 0 := by
  classical
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    Prod.mk.injEq]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans (Finset.sum_ite_eq' T g fun _ => (1 : ZMod 2))
  by_cases h : t = g
  · simp [h]
  · simp [h]

open Classical in
theorem coeff_cayleyElement (g : G) (π : TensorHeisenbergGroup I J) :
    (cayleyElement C T).coeff (g, π) =
      (pairingElement C).coeff (g, π) + (pairingElement C).coeff (g⁻¹, π⁻¹) +
        if g ∈ T then 1 else 0 := by
  rw [cayleyElement, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply,
    B0080.coeff_mapDomain_inv, Prod.inv_mk, coeff_sum_single_prod]

theorem coeff_cayleyElement_inv (hT : ∀ t ∈ T, t⁻¹ ∈ T) (γ : G × TensorHeisenbergGroup I J) :
    (cayleyElement C T).coeff γ⁻¹ = (cayleyElement C T).coeff γ := by
  classical
  obtain ⟨g, π⟩ := γ
  have hmem : g⁻¹ ∈ T ↔ g ∈ T := ⟨fun h => inv_inv g ▸ hT _ h, hT g⟩
  rw [Prod.inv_mk, coeff_cayleyElement, coeff_cayleyElement, inv_inv, inv_inv,
    if_congr hmem rfl rfl, add_comm ((pairingElement C).coeff (g⁻¹, π⁻¹))]

theorem mem_cayleyGeneratingSet (γ : G × TensorHeisenbergGroup I J) :
    γ ∈ cayleyGeneratingSet C T ↔ (cayleyElement C T).coeff γ ≠ 0 :=
  Finsupp.mem_support_iff

theorem inv_mem_cayleyGeneratingSet (hT : ∀ t ∈ T, t⁻¹ ∈ T) :
    ∀ s ∈ cayleyGeneratingSet C T, s⁻¹ ∈ cayleyGeneratingSet C T := by
  intro s hs
  rw [mem_cayleyGeneratingSet, coeff_cayleyElement_inv C T hT]
  exact (mem_cayleyGeneratingSet C T s).mp hs

theorem one_notMem_cayleyGeneratingSet (h1 : (1 : G) ∉ T) :
    (1 : G × TensorHeisenbergGroup I J) ∉ cayleyGeneratingSet C T := by
  classical
  rw [mem_cayleyGeneratingSet, not_not, Prod.one_eq_mk, coeff_cayleyElement, inv_one, inv_one]
  simp only [h1, ↓reduceIte, add_zero]
  linear_combination (pairingElement C).coeff (1, 1) * TensorHeisenbergGroup.two_eq_zero_zmod_two

omit [Group G] [DecidableEq I] [DecidableEq J] in
theorem coeff_eq_zero_of_notMem_entrySupport {g : G} (hg : g ∉ entrySupport C) (i : I) (j : J) :
    (C i j).coeff g = 0 := by
  classical
  by_contra h
  exact hg (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩)

theorem coeff_pairingElement_of_notMem {g : G} (hg : g ∉ entrySupport C)
    (π : TensorHeisenbergGroup I J) : (pairingElement C).coeff (g, π) = 0 := by
  rw [coeff_pairingElement]
  simp [coeff_eq_zero_of_notMem_entrySupport C hg]

theorem mem_cayleyGeneratingSet_of_mem
    (hTE : ∀ t ∈ T, t ∉ entrySupport C ∧ t⁻¹ ∉ entrySupport C) {t : G} (ht : t ∈ T)
    (π : TensorHeisenbergGroup I J) : (t, π) ∈ cayleyGeneratingSet C T := by
  classical
  rw [mem_cayleyGeneratingSet, coeff_cayleyElement, coeff_pairingElement_of_notMem C (hTE t ht).1,
    coeff_pairingElement_of_notMem C (hTE t ht).2]
  simp only [ht, ↓reduceIte, zero_add]
  exact one_ne_zero

theorem closure_cayleyGeneratingSet (hgen : Subgroup.closure (T : Set G) = ⊤)
    (hTE : ∀ t ∈ T, t ∉ entrySupport C ∧ t⁻¹ ∉ entrySupport C) (hne : T.Nonempty) :
    Subgroup.closure (cayleyGeneratingSet C T : Set (G × TensorHeisenbergGroup I J)) = ⊤ := by
  obtain ⟨t, ht⟩ := hne
  set H := Subgroup.closure (cayleyGeneratingSet C T : Set (G × TensorHeisenbergGroup I J))
  have hmem : ∀ π, (t, π) ∈ H := fun π =>
    Subgroup.subset_closure (mem_cayleyGeneratingSet_of_mem C T hTE ht π)
  have hP : ∀ π : TensorHeisenbergGroup I J, ((1 : G), π) ∈ H := by
    intro π
    have e : ((1 : G), π) = (t, (1 : TensorHeisenbergGroup I J))⁻¹ * (t, π) := by
      rw [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel, inv_one, one_mul]
    rw [e]
    exact H.mul_mem (H.inv_mem (hmem 1)) (hmem π)
  have hG : ∀ g : G, (g, (1 : TensorHeisenbergGroup I J)) ∈ H := by
    intro g
    have hg : g ∈ Subgroup.closure (T : Set G) := hgen ▸ Subgroup.mem_top g
    have h1 : (MonoidHom.inl G (TensorHeisenbergGroup I J)) g ∈
        (Subgroup.closure (T : Set G)).map (MonoidHom.inl G (TensorHeisenbergGroup I J)) :=
      Subgroup.mem_map_of_mem _ hg
    rw [MonoidHom.map_closure, MonoidHom.inl_apply] at h1
    refine Subgroup.closure_mono ?_ h1
    rintro _ ⟨t', ht', rfl⟩
    exact mem_cayleyGeneratingSet_of_mem C T hTE ht' 1
  rw [eq_top_iff]
  rintro ⟨g, π⟩ -
  have e : (g, π) = (g, (1 : TensorHeisenbergGroup I J)) * ((1 : G), π) := by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  rw [e]
  exact H.mul_mem (hG g) (hP π)

theorem card_le_card_cayleyGeneratingSet
    (hTE : ∀ t ∈ T, t ∉ entrySupport C ∧ t⁻¹ ∉ entrySupport C) (hne : T.Nonempty) :
    Fintype.card (TensorHeisenbergGroup I J) ≤ (cayleyGeneratingSet C T).card := by
  obtain ⟨t, ht⟩ := hne
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun π => (t, π)) ?_ ?_
  · intro π _
    exact mem_cayleyGeneratingSet_of_mem C T hTE ht π
  · intro a _ b _ h
    exact (Prod.mk.inj h).2

theorem sum_cayleyGeneratingSet {H : Type*} (f : G × TensorHeisenbergGroup I J → H) :
    ∑ s ∈ cayleyGeneratingSet C T, single (f s) (1 : ZMod 2) = mapDomain f (cayleyElement C T) :=
  sum_support_single_map f _

end

end B0146
