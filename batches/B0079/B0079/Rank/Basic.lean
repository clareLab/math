module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

namespace B0079

open Module

variable {K X Y X' Y' : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y'] {ι ι' : Type*}

def imageSum (M : ι → X →ₗ[K] Y) (U : Submodule K X) : Submodule K Y :=
  ⨆ a, U.map (M a)

theorem map_le_imageSum (M : ι → X →ₗ[K] Y) (U : Submodule K X) (a : ι) :
    U.map (M a) ≤ imageSum M U :=
  le_iSup (fun a => U.map (M a)) a

theorem apply_mem_imageSum (M : ι → X →ₗ[K] Y) {U : Submodule K X} (a : ι) {x : X}
    (hx : x ∈ U) : M a x ∈ imageSum M U :=
  map_le_imageSum M U a ⟨x, hx, rfl⟩

theorem imageSum_le_iff {M : ι → X →ₗ[K] Y} {U : Submodule K X} {V : Submodule K Y} :
    imageSum M U ≤ V ↔ ∀ a, ∀ x ∈ U, M a x ∈ V := by
  constructor
  · intro h a x hx
    exact h (apply_mem_imageSum M a hx)
  · intro h
    refine iSup_le fun a => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

theorem imageSum_mono (M : ι → X →ₗ[K] Y) {U U' : Submodule K X} (h : U ≤ U') :
    imageSum M U ≤ imageSum M U' :=
  iSup_mono fun _ => Submodule.map_mono h

theorem imageSum_comp (M : ι → X →ₗ[K] Y) (β : Y →ₗ[K] Y') (U : Submodule K X) :
    imageSum (fun a => β ∘ₗ M a) U = (imageSum M U).map β := by
  simp only [imageSum, Submodule.map_iSup, Submodule.map_comp]

theorem imageSum_le_of_eq_neg {M : ι → X →ₗ[K] Y} {M' : ι' → X →ₗ[K] Y}
    (h : ∀ b, ∃ a, M' b = M a ∨ M' b = -M a) (U : Submodule K X) :
    imageSum M' U ≤ imageSum M U :=
  imageSum_le_iff.2 fun b x hx => by
    obtain ⟨a, ha | ha⟩ := h b
    · rw [ha]
      exact apply_mem_imageSum M a hx
    · rw [ha, LinearMap.neg_apply, ← map_neg]
      exact apply_mem_imageSum M a (U.neg_mem hx)

noncomputable def ncRank (M : ι → X →ₗ[K] Y) : ℕ :=
  sInf (Set.range fun U : Submodule K X =>
    finrank K X - finrank K U + finrank K (imageSum M U))

theorem ncRank_le (M : ι → X →ₗ[K] Y) (U : Submodule K X) :
    ncRank M ≤ finrank K X - finrank K U + finrank K (imageSum M U) :=
  Nat.sInf_le ⟨U, rfl⟩

theorem exists_ncRank_eq (M : ι → X →ₗ[K] Y) :
    ∃ U : Submodule K X, finrank K X - finrank K U + finrank K (imageSum M U) = ncRank M :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem le_ncRank {M : ι → X →ₗ[K] Y} {r : ℕ}
    (h : ∀ U : Submodule K X, r ≤ finrank K X - finrank K U + finrank K (imageSum M U)) :
    r ≤ ncRank M := by
  obtain ⟨U, hU⟩ := exists_ncRank_eq M
  exact hU ▸ h U

variable [FiniteDimensional K X] [FiniteDimensional K Y]

omit [FiniteDimensional K X] in
theorem ncRank_le_of_mapsTo (M : ι → X →ₗ[K] Y) (U : Submodule K X) (V : Submodule K Y)
    (h : ∀ a, ∀ x ∈ U, M a x ∈ V) :
    ncRank M ≤ finrank K X - finrank K U + finrank K V :=
  (ncRank_le M U).trans (Nat.add_le_add_left (Submodule.finrank_mono (imageSum_le_iff.2 h)) _)

omit [FiniteDimensional K X] in
theorem ncRank_le_finrank_source (M : ι → X →ₗ[K] Y) : ncRank M ≤ finrank K X := by
  have h := ncRank_le_of_mapsTo M ⊥ ⊥ fun a x hx => by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  simpa using h

omit [FiniteDimensional K X] in
theorem ncRank_le_finrank_target (M : ι → X →ₗ[K] Y) : ncRank M ≤ finrank K Y := by
  have h := ncRank_le_of_mapsTo M ⊤ ⊤ fun _ _ _ => Submodule.mem_top
  simpa using h

theorem finrank_iSup_le_sum [Fintype ι] (p : ι → Submodule K Y) :
    finrank K ↥(⨆ a, p a) ≤ ∑ a, finrank K (p a) := by
  classical
  suffices h : ∀ s : Finset ι, finrank K ↥(s.sup p) ≤ ∑ a ∈ s, finrank K (p a) by
    have h' := h Finset.univ
    rwa [Finset.sup_univ_eq_iSup] at h'
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

omit [FiniteDimensional K X] in
theorem ncRank_le_sum_finrank_range [Fintype ι] (M : ι → X →ₗ[K] Y) :
    ncRank M ≤ ∑ a, finrank K (LinearMap.range (M a)) := by
  have h := ncRank_le M ⊤
  simp only [finrank_top, Nat.sub_self, zero_add] at h
  have he : imageSum M ⊤ = ⨆ a, LinearMap.range (M a) :=
    iSup_congr fun a => (LinearMap.range_eq_map (M a)).symm
  rw [he] at h
  exact h.trans (finrank_iSup_le_sum _)

omit [FiniteDimensional K X] in
theorem ncRank_mono {M : ι → X →ₗ[K] Y} {M' : ι' → X →ₗ[K] Y}
    (h : ∀ U, imageSum M' U ≤ imageSum M U) : ncRank M' ≤ ncRank M := by
  obtain ⟨U, hU⟩ := exists_ncRank_eq M
  rw [← hU]
  exact (ncRank_le M' U).trans (Nat.add_le_add_left (Submodule.finrank_mono (h U)) _)

omit [FiniteDimensional K X] in
theorem ncRank_le_of_members (M : ι → X →ₗ[K] Y) (M' : ι' → X →ₗ[K] Y)
    (h : ∀ b, ∃ a, M' b = M a ∨ M' b = -M a) : ncRank M' ≤ ncRank M :=
  ncRank_mono fun U => imageSum_le_of_eq_neg h U

theorem ncRank_eq_finrank_of_sum [Fintype ι] (M : ι → X →ₗ[K] X)
    (h : ∑ a, M a = LinearMap.id) : ncRank M = finrank K X := by
  refine le_antisymm (ncRank_le_finrank_source M) (le_ncRank fun U => ?_)
  have hU : U ≤ imageSum M U := fun x hx => by
    have hx' : x = ∑ a, M a x := by
      rw [← LinearMap.sum_apply, h, LinearMap.id_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => apply_mem_imageSum M a hx
  have h1 := Submodule.finrank_mono hU
  have h2 := Submodule.finrank_le U
  omega

omit [FiniteDimensional K Y] in
theorem finrank_le_of_ncRank_eq {M : ι → X →ₗ[K] Y} (h : ncRank M = finrank K X)
    (U : Submodule K X) : finrank K U ≤ finrank K (imageSum M U) := by
  have h1 := ncRank_le M U
  have h2 := Submodule.finrank_le U
  omega

theorem ncRank_eq_of_finrank_le {M : ι → X →ₗ[K] Y}
    (h : ∀ U : Submodule K X, finrank K U ≤ finrank K (imageSum M U)) :
    ncRank M = finrank K X := by
  refine le_antisymm (ncRank_le_finrank_source M) (le_ncRank fun U => ?_)
  have h1 := h U
  have h2 := Submodule.finrank_le U
  omega

theorem finrank_map_add_finrank_inf_ker {Z : Type*} [AddCommGroup Z] [Module K Z]
    (f : X →ₗ[K] Z) (S : Submodule K X) :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict] at h
  rw [← h]
  congr 1
  have hk : LinearMap.ker (f.domRestrict S) = (LinearMap.ker f).comap S.subtype := by
    ext x
    simp
  rw [hk, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]

theorem finrank_sub_finrank_comap_le [FiniteDimensional K X'] (α : X' →ₗ[K] X)
    (U : Submodule K X) :
    finrank K X' - finrank K (U.comap α) ≤ finrank K X - finrank K U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (U.mkQ ∘ₗ α)
  have h2 : LinearMap.ker (U.mkQ ∘ₗ α) = U.comap α := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h3 := Submodule.finrank_quotient_add_finrank U
  have h4 := Submodule.finrank_le (LinearMap.range (U.mkQ ∘ₗ α))
  rw [h2] at h1
  omega

theorem ncRank_comp_le [FiniteDimensional K X'] [FiniteDimensional K Y']
    (M : ι → X →ₗ[K] Y) (α : X' →ₗ[K] X) (β : Y →ₗ[K] Y') :
    ncRank (fun a => β ∘ₗ M a ∘ₗ α) ≤ ncRank M := by
  obtain ⟨U, hU⟩ := exists_ncRank_eq M
  refine (ncRank_le_of_mapsTo _ (U.comap α) ((imageSum M U).map β) fun a x hx =>
    ⟨M a (α x), apply_mem_imageSum M a hx, rfl⟩).trans ?_
  rw [← hU]
  exact add_le_add (finrank_sub_finrank_comap_le α U) (Submodule.finrank_map_le β _)

theorem finrank_comap_of_surjective [FiniteDimensional K Y'] (β : Y →ₗ[K] Y')
    (hβ : Function.Surjective β) (W : Submodule K Y') :
    finrank K (W.comap β) = finrank K W + finrank K (LinearMap.ker β) := by
  have h := finrank_map_add_finrank_inf_ker β (W.comap β)
  rw [Submodule.map_comap_eq_of_surjective hβ] at h
  have hle : LinearMap.ker β ≤ W.comap β := fun x hx => by
    rw [LinearMap.mem_ker] at hx
    simp [Submodule.mem_comap, hx]
  rw [inf_eq_right.2 hle] at h
  exact h.symm

theorem ncRank_le_comp_add [FiniteDimensional K X'] [FiniteDimensional K Y']
    (M : ι → X →ₗ[K] Y) (α : X' →ₗ[K] X) (hα : Function.Injective α) (β : Y →ₗ[K] Y')
    (hβ : Function.Surjective β) :
    ncRank M ≤ ncRank (fun a => β ∘ₗ M a ∘ₗ α) + (finrank K X - finrank K X') +
      finrank K (LinearMap.ker β) := by
  obtain ⟨U, hU⟩ := exists_ncRank_eq (fun a => β ∘ₗ M a ∘ₗ α)
  have hmaps : ∀ a, ∀ x ∈ U.map α,
      M a x ∈ (imageSum (fun a => β ∘ₗ M a ∘ₗ α) U).comap β := by
    rintro a _ ⟨x, hx, rfl⟩
    exact apply_mem_imageSum (fun a => β ∘ₗ M a ∘ₗ α) a hx
  refine (ncRank_le_of_mapsTo M _ _ hmaps).trans ?_
  rw [← hU, finrank_comap_of_surjective β hβ,
    ← (Submodule.equivMapOfInjective α hα U).finrank_eq]
  have h1 := LinearMap.finrank_le_finrank_of_injective hα
  have h2 := Submodule.finrank_le U
  omega

theorem ncRank_equiv_comp [FiniteDimensional K X'] [FiniteDimensional K Y']
    (M : ι → X →ₗ[K] Y) (e₁ : X' ≃ₗ[K] X) (e₂ : Y ≃ₗ[K] Y') :
    ncRank (fun a => (e₂ : Y →ₗ[K] Y') ∘ₗ M a ∘ₗ (e₁ : X' →ₗ[K] X)) = ncRank M := by
  refine le_antisymm (ncRank_comp_le M _ _) (le_trans (le_of_eq ?_)
    (ncRank_comp_le (fun a => (e₂ : Y →ₗ[K] Y') ∘ₗ M a ∘ₗ (e₁ : X' →ₗ[K] X))
      (e₁.symm : X →ₗ[K] X') (e₂.symm : Y' →ₗ[K] Y)))
  congr 1
  funext a
  ext x
  simp

end B0079
