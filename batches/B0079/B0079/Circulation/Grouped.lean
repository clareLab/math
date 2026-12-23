module

public import B0079.Circulation.Square
public import B0079.Rank.Deletion
public import B0079.Rank.Dual

@[expose] public section

namespace B0079

open B0073 Finset Matrix Module

variable {Vg Seg Left Gr : Type*} [Fintype Vg] [DecidableEq Vg] [Fintype Seg] [DecidableEq Seg]
  [Fintype Left] [DecidableEq Left] [Fintype Gr] [DecidableEq Gr]

section Transfer

variable {K X Y X' Y' X'' Y'' : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']
  [AddCommGroup X''] [Module K X''] [AddCommGroup Y''] [Module K Y'']

def compHom (β : Y →ₗ[K] Y') (α : X' →ₗ[K] X) : (X →ₗ[K] Y) →+ (X' →ₗ[K] Y') where
  toFun f := β ∘ₗ f ∘ₗ α
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

theorem compHom_injective (β : Y →ₗ[K] Y') (hβ : Function.Injective β) (α : X' →ₗ[K] X)
    (hα : Function.Surjective α) : Function.Injective (compHom β α) := by
  intro f g h
  ext x
  obtain ⟨z, rfl⟩ := hα x
  exact hβ (LinearMap.congr_fun h z)

omit [Fintype Vg] [DecidableEq Seg] in
theorem IsCirculation.transfer {ends : Seg → Vg × Vg} {M : Seg → X →ₗ[K] Y}
    (hM : IsCirculation ends M) {N : Seg → X' →ₗ[K] Y'} (α : X'' →ₗ[K] X')
    (hα : Function.Surjective α) (β : Y' →ₗ[K] Y'') (hβ : Function.Injective β)
    (α' : X'' →ₗ[K] X) (β' : Y →ₗ[K] Y'')
    (h : ∀ σ, β ∘ₗ N σ ∘ₗ α = β' ∘ₗ M σ ∘ₗ α') : IsCirculation ends N := by
  refine IsCirculation.of_map (compHom β α) (compHom_injective β hβ α hα) ?_
  have := hM.map (compHom β' α')
  convert this using 2 with σ
  exact h σ

def dualHom : (X →ₗ[K] Y) →+ (Module.Dual K Y →ₗ[K] Module.Dual K X) where
  toFun f := f.dualMap
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

end Transfer

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [AddCommGroup Y]
  [Module ℂ Y] [FiniteDimensional ℂ Y]

def matrixHom {m : ℕ} (eX : X ≃ₗ[ℂ] (Fin m → ℂ)) (eY : Y ≃ₗ[ℂ] (Fin m → ℂ)) :
    (X →ₗ[ℂ] Y) →+ Matrix (Fin m) (Fin m) ℂ where
  toFun f := LinearMap.toMatrix' ((eY : Y →ₗ[ℂ] Fin m → ℂ) ∘ₗ f ∘ₗ (eX.symm : _ →ₗ[ℂ] X))
  map_zero' := by simp
  map_add' f g := by simp [LinearMap.add_comp, LinearMap.comp_add]

theorem grouped_inequality_of_injective {ends : Seg → Vg × Vg} {d : ℝ} (hd : 1 < d)
    (hpot : HasPotentialProperty ends d) (M : Left → Seg → X →ₗ[ℂ] Y)
    (hM : ∀ u, IsCirculation ends (M u)) (grp : Left → Seg → Gr)
    (hG1 : ∀ u, Function.Injective (grp u))
    (hG2 : ∀ u u' σ σ' τ τ', u ≠ u' → grp u σ = grp u' σ' → grp u τ = grp u' τ' →
      grp u σ = grp u τ)
    (hinj : ncRank (fun p : Left × Seg => M p.1 p.2) = finrank ℂ X) :
    (d - 1) * finrank ℂ X ≤ ∑ w, (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} =>
      M p.1.1 p.1.2) : ℝ) := by
  obtain ⟨W, hWdim, hWν⟩ := exists_square_quotient (fun p : Left × Seg => M p.1 p.2) hinj
  generalize hm : finrank ℂ X = m at hWdim hWν ⊢
  obtain ⟨eX⟩ : Nonempty (X ≃ₗ[ℂ] (Fin m → ℂ)) :=
    ⟨(Module.finBasisOfFinrankEq ℂ X hm).equivFun⟩
  obtain ⟨eY⟩ : Nonempty ((Y ⧸ W) ≃ₗ[ℂ] (Fin m → ℂ)) :=
    ⟨(Module.finBasisOfFinrankEq ℂ (Y ⧸ W) hWdim).equivFun⟩
  obtain ⟨A, hAd⟩ : ∃ A : Left → Seg → Matrix (Fin m) (Fin m) ℂ,
      ∀ u σ, A u σ = matrixHom eX eY (compHom W.mkQ LinearMap.id (M u σ)) := ⟨_, fun _ _ => rfl⟩
  have hA : ∀ u, IsCirculation ends (A u) := fun u => by
    have := (hM u).map ((matrixHom eX eY).comp (compHom W.mkQ LinearMap.id))
    convert this using 2 with σ
    rw [hAd]
    rfl
  have hlin : ∀ u σ, Matrix.toLin' (A u σ) =
      (eY : (Y ⧸ W) →ₗ[ℂ] Fin m → ℂ) ∘ₗ (W.mkQ ∘ₗ M u σ) ∘ₗ
        (eX.symm : (Fin m → ℂ) →ₗ[ℂ] X) := by
    intro u σ
    rw [hAd]
    simp only [matrixHom, compHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.toLin'_toMatrix',
      LinearMap.comp_id]
  have hinj' : ncRank (fun p : Left × Seg => Matrix.toLin' (A p.1 p.2)) =
      Fintype.card (Fin m) := by
    simp only [hlin]
    rw [ncRank_equiv_comp (fun p : Left × Seg => W.mkQ ∘ₗ M p.1 p.2) eX.symm eY, hWν,
      Fintype.card_fin]
  have h := card_le_sum_ncRank_of_grouped hd hpot A hA grp hG1 hG2 hinj'
  rw [Fintype.card_fin] at h
  refine h.trans (Finset.sum_le_sum fun w _ => Nat.cast_le.2 ?_)
  have h2 := ncRank_comp_le (fun p : {p : Left × Seg // grp p.1 p.2 = w} => M p.1.1 p.1.2)
    (eX.symm : (Fin m → ℂ) →ₗ[ℂ] X) ((eY : (Y ⧸ W) →ₗ[ℂ] Fin m → ℂ) ∘ₗ W.mkQ)
  simp only [LinearMap.comp_assoc] at h2
  simp only [hlin]
  exact h2

theorem grouped_inequality {ends : Seg → Vg × Vg} {d : ℝ} (hd : 1 < d)
    (hpot : HasPotentialProperty ends d) (M : Left → Seg → X →ₗ[ℂ] Y)
    (hM : ∀ u, IsCirculation ends (M u)) (grp : Left → Seg → Gr)
    (hG1 : ∀ u, Function.Injective (grp u))
    (hG2 : ∀ u u' σ σ' τ τ', u ≠ u' → grp u σ = grp u' σ' → grp u τ = grp u' τ' →
      grp u σ = grp u τ) :
    (d - 1) * ncRank (fun p : Left × Seg => M p.1 p.2) ≤
      ∑ w, (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => M p.1.1 p.1.2) : ℝ) := by
  set F : Left × Seg → X →ₗ[ℂ] Y := fun p => M p.1 p.2
  obtain ⟨U, hU⟩ := exists_ncRank_eq F
  set V := imageSum F U
  have hUV : ∀ p, ∀ x ∈ U, F p x ∈ V := fun p _ hx => apply_mem_imageSum F p hx
  let Mb : Left → Seg → (X ⧸ U) →ₗ[ℂ] (Y ⧸ V) := fun u σ => quotientFamily F U V hUV (u, σ)
  let Ma : Left → Seg → U →ₗ[ℂ] V := fun u σ => restrictFamily F U V hUV (u, σ)
  let Md : Left → Seg → Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ U := fun u σ => (Ma u σ).dualMap
  have hMb : ∀ u, IsCirculation ends (Mb u) := fun u =>
    IsCirculation.transfer (hM u) U.mkQ (Submodule.mkQ_surjective U) LinearMap.id
      Function.injective_id LinearMap.id V.mkQ fun σ => quotientFamily_comp_mkQ F U V hUV (u, σ)
  have hMa : ∀ u, IsCirculation ends (Ma u) := fun u =>
    IsCirculation.transfer (hM u) LinearMap.id Function.surjective_id V.subtype
      Subtype.val_injective U.subtype LinearMap.id
      fun σ => subtype_comp_restrictFamily F U V hUV (u, σ)
  have hMd : ∀ u, IsCirculation ends (Md u) := fun u => (hMa u).map dualHom
  have hνb : ncRank (fun p : Left × Seg => Mb p.1 p.2) = finrank ℂ (X ⧸ U) :=
    ncRank_quotientFamily F U hU
  have hνa : ncRank (fun p : Left × Seg => Ma p.1 p.2) = finrank ℂ V :=
    ncRank_restrictFamily F U hU
  have hνd : ncRank (fun p : Left × Seg => Md p.1 p.2) = finrank ℂ (Module.Dual ℂ V) := by
    rw [Subspace.dual_finrank_eq, ← hνa]
    exact ncRank_dualMap (fun p : Left × Seg => Ma p.1 p.2)
  have hb := grouped_inequality_of_injective hd hpot Mb hMb grp hG1 hG2 hνb
  have hdl := grouped_inequality_of_injective hd hpot Md hMd grp hG1 hG2 hνd
  rw [Subspace.dual_finrank_eq] at hdl
  have hgroup : ∀ w, (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => Md p.1.1 p.1.2) :
      ℝ) + ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => Mb p.1.1 p.1.2) ≤
      ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => M p.1.1 p.1.2) := fun w => by
    have h1 := ncRank_restrict_add_quotient_le F U V hUV
      (fun p : {p : Left × Seg // grp p.1 p.2 = w} => p.1)
    have e : ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => Md p.1.1 p.1.2) =
        ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => restrictFamily F U V hUV p.1) :=
      ncRank_dualMap (fun p : {p : Left × Seg // grp p.1 p.2 = w} => Ma p.1.1 p.1.2)
    rw [e]
    exact_mod_cast h1
  have hq := Submodule.finrank_quotient_add_finrank U
  have hle := Submodule.finrank_le U
  have hν : (ncRank F : ℝ) = finrank ℂ (X ⧸ U) + finrank ℂ V := by
    rw [← hU]
    push_cast [Nat.cast_sub hle]
    have : (finrank ℂ (X ⧸ U) : ℝ) + finrank ℂ U = finrank ℂ X := by exact_mod_cast hq
    linarith
  rw [hν]
  calc (d - 1) * ((finrank ℂ (X ⧸ U) : ℝ) + finrank ℂ V) =
        (d - 1) * finrank ℂ (X ⧸ U) + (d - 1) * finrank ℂ V := by ring
    _ ≤ _ := add_le_add hb hdl
    _ = ∑ w, ((ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => Md p.1.1 p.1.2) : ℝ) +
        ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} => Mb p.1.1 p.1.2)) := by
      rw [Finset.sum_add_distrib, add_comm]
    _ ≤ _ := Finset.sum_le_sum fun w _ => hgroup w

end B0079
