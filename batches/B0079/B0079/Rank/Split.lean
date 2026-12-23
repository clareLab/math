module

public import B0079.Rank.Basic

@[expose] public section

namespace B0079

open Module

variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [AddCommGroup Z] [Module K Z] {ι ι' : Type*}

theorem imageSum_comp_right (M : ι → X →ₗ[K] Y) (α : Z →ₗ[K] X) (U : Submodule K Z) :
    imageSum (fun a => M a ∘ₗ α) U = imageSum M (U.map α) := by
  simp only [imageSum, Submodule.map_comp]

def restrictFamily (M : ι → X →ₗ[K] Y) (U : Submodule K X) (V : Submodule K Y)
    (h : ∀ a, ∀ x ∈ U, M a x ∈ V) (a : ι) : U →ₗ[K] V :=
  (M a).restrict (h a)

def quotientFamily (M : ι → X →ₗ[K] Y) (U : Submodule K X) (V : Submodule K Y)
    (h : ∀ a, ∀ x ∈ U, M a x ∈ V) (a : ι) : (X ⧸ U) →ₗ[K] (Y ⧸ V) :=
  U.mapQ V (M a) (h a)

theorem subtype_comp_restrictFamily (M : ι → X →ₗ[K] Y) (U : Submodule K X)
    (V : Submodule K Y) (h : ∀ a, ∀ x ∈ U, M a x ∈ V) (a : ι) :
    V.subtype ∘ₗ restrictFamily M U V h a = M a ∘ₗ U.subtype := by
  ext x
  rfl

theorem quotientFamily_comp_mkQ (M : ι → X →ₗ[K] Y) (U : Submodule K X)
    (V : Submodule K Y) (h : ∀ a, ∀ x ∈ U, M a x ∈ V) (a : ι) :
    quotientFamily M U V h a ∘ₗ U.mkQ = V.mkQ ∘ₗ M a := by
  ext x
  rfl

theorem finrank_map_mkQ_add [FiniteDimensional K Y] (S W : Submodule K Y) :
    finrank K (S.map W.mkQ) + finrank K W = finrank K ↥(S ⊔ W) := by
  have h := finrank_map_add_finrank_inf_ker W.mkQ (S ⊔ W)
  rw [Submodule.ker_mkQ, inf_eq_right.2 le_sup_right, Submodule.map_sup,
    Submodule.mkQ_map_self, sup_bot_eq] at h
  exact h

variable [FiniteDimensional K X] [FiniteDimensional K Y]

theorem ncRank_restrictFamily (M : ι → X →ₗ[K] Y) (U : Submodule K X)
    (hU : finrank K X - finrank K U + finrank K (imageSum M U) = ncRank M) :
    ncRank (restrictFamily M U (imageSum M U) fun a _ hx => apply_mem_imageSum M a hx) =
      finrank K (imageSum M U) := by
  set V := imageSum M U
  set r := restrictFamily M U V fun a _ hx => apply_mem_imageSum M a hx
  refine le_antisymm (ncRank_le_finrank_target r) (le_ncRank fun U' => ?_)
  change finrank K V ≤ finrank K U - finrank K U' + finrank K (imageSum r U')
  have himg : imageSum M (U'.map U.subtype) = (imageSum r U').map V.subtype := by
    rw [← imageSum_comp_right, ← imageSum_comp]
    congr 1
  have h1 : finrank K X - finrank K U + finrank K V ≤
      finrank K X - finrank K U' + finrank K (imageSum r U') := by
    have h := ncRank_le M (U'.map U.subtype)
    rw [himg, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq] at h
    rw [hU]
    exact h
  have h2 : finrank K U' ≤ finrank K U := Submodule.finrank_le U'
  have h3 : finrank K U ≤ finrank K X := Submodule.finrank_le U
  omega

theorem ncRank_quotientFamily (M : ι → X →ₗ[K] Y) (U : Submodule K X)
    (hU : finrank K X - finrank K U + finrank K (imageSum M U) = ncRank M) :
    ncRank (quotientFamily M U (imageSum M U) fun a _ hx => apply_mem_imageSum M a hx) =
      finrank K (X ⧸ U) := by
  set V := imageSum M U
  set q := quotientFamily M U V fun a _ hx => apply_mem_imageSum M a hx
  refine le_antisymm (ncRank_le_finrank_source q) (le_ncRank fun U' => ?_)
  change finrank K (X ⧸ U) ≤ finrank K (X ⧸ U) - finrank K U' + finrank K (imageSum q U')
  set U'' := U'.comap U.mkQ
  have hUU : U ≤ U'' := fun x hx => by
    simp [U'', Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero U).2 hx]
  have hmap : U''.map U.mkQ = U' := Submodule.map_comap_eq_of_surjective U.mkQ_surjective U'
  have himg : imageSum q U' = (imageSum M U'').map V.mkQ := by
    rw [← hmap, ← imageSum_comp_right, ← imageSum_comp]
    congr 1
  have hV : V ≤ imageSum M U'' := imageSum_mono M hUU
  have h1 : finrank K X - finrank K U + finrank K V ≤
      finrank K X - finrank K U'' + finrank K (imageSum M U'') := by
    rw [hU]
    exact ncRank_le M U''
  have h2 : finrank K (imageSum q U') + finrank K V = finrank K (imageSum M U'') := by
    have h := finrank_map_mkQ_add (imageSum M U'') V
    rw [sup_eq_left.2 hV, ← himg] at h
    exact h
  have h3 : finrank K U' + finrank K U = finrank K U'' := by
    have h := finrank_map_add_finrank_inf_ker U.mkQ U''
    rw [hmap, Submodule.ker_mkQ, inf_eq_right.2 hUU] at h
    exact h
  have h4 : finrank K (X ⧸ U) + finrank K U = finrank K X :=
    Submodule.finrank_quotient_add_finrank U
  have h5 : finrank K U'' ≤ finrank K X := Submodule.finrank_le U''
  have h6 : finrank K U' ≤ finrank K (X ⧸ U) := Submodule.finrank_le U'
  omega

theorem ncRank_restrict_add_quotient_le (M : ι → X →ₗ[K] Y) (U : Submodule K X)
    (V : Submodule K Y) (h : ∀ a, ∀ x ∈ U, M a x ∈ V) (f : ι' → ι) :
    ncRank (fun b => restrictFamily M U V h (f b)) +
      ncRank (fun b => quotientFamily M U V h (f b)) ≤ ncRank (fun b => M (f b)) := by
  obtain ⟨UG, hUG⟩ := exists_ncRank_eq (fun b => M (f b))
  set VG := imageSum (fun b => M (f b)) UG
  have hr := ncRank_le_of_mapsTo (fun b => restrictFamily M U V h (f b)) (UG.comap U.subtype)
    (VG.comap V.subtype) fun b x hx => apply_mem_imageSum (fun b => M (f b)) b hx
  have hq := ncRank_le_of_mapsTo (fun b => quotientFamily M U V h (f b)) (UG.map U.mkQ)
    (VG.map V.mkQ) fun b => by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨M (f b) x, apply_mem_imageSum (fun b => M (f b)) b hx, rfl⟩
  rw [← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype,
    ← Submodule.finrank_map_subtype_eq V, Submodule.map_comap_subtype] at hr
  have e1 := finrank_map_add_finrank_inf_ker U.mkQ UG
  have e2 := finrank_map_add_finrank_inf_ker V.mkQ VG
  rw [Submodule.ker_mkQ] at e1 e2
  rw [inf_comm] at e1 e2
  have e3 := Submodule.finrank_quotient_add_finrank U
  have e4 := Submodule.finrank_le (UG.map U.mkQ)
  have e5 := Submodule.finrank_le (U ⊓ UG : Submodule K X)
  have e6 : finrank K ↥(U ⊓ UG) ≤ finrank K U := Submodule.finrank_mono inf_le_left
  have e7 := Submodule.finrank_le UG
  rw [← hUG]
  omega

end B0079
