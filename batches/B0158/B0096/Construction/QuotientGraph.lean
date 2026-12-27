module

public import B0096.ArtinGroup.ResiduallyP
public import B0096.Homology.Subdivision
public import B0096.GroupAction.Coordinate
public import B0096.Construction.Complex
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

namespace B0096

noncomputable section

open Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (hL : IsInvariant (FreeGroup (Fin r)) L)

local notation "𝒜" => RightAngledArtinGroup (subdivisionGraph L)

def faceSmul (γ : FreeGroup (Fin r)) (s : L.faces) : L.faces :=
  ⟨γ • s.1, hL γ s.1 s.2⟩

theorem faceSmul_one (s : L.faces) : faceSmul hL 1 s = s :=
  Subtype.ext (one_smul _ _)

theorem faceSmul_mul (γ δ : FreeGroup (Fin r)) (s : L.faces) :
    faceSmul hL (γ * δ) s = faceSmul hL γ (faceSmul hL δ s) :=
  Subtype.ext (mul_smul _ _ _)

theorem adj_faceSmul_iff (γ : FreeGroup (Fin r)) (s t : L.faces) :
    (subdivisionGraph L).Adj (faceSmul hL γ s) (faceSmul hL γ t) ↔ (subdivisionGraph L).Adj s t :=
  (subdivisionAut L hL γ).map_rel_iff

theorem not_adj_faceSmul (γ : FreeGroup (Fin r)) (s : L.faces) :
    ¬ (subdivisionGraph L).Adj s (faceSmul hL γ s) := by
  have hc : (faceSmul hL γ s).1.card = s.1.card := Finset.card_smul_finset _ _
  rintro (h | h)
  · have := Finset.card_lt_card h
    omega
  · have := Finset.card_lt_card h
    omega

def faceSetoid (Λ : Subgroup (FreeGroup (Fin r))) : Setoid L.faces where
  r s t := ∃ γ ∈ Λ, faceSmul hL γ s = t
  iseqv :=
    { refl := fun s => ⟨1, Λ.one_mem, faceSmul_one hL s⟩
      symm := fun ⟨γ, hγ, e⟩ => ⟨γ⁻¹, Λ.inv_mem hγ, by
        rw [← e, ← faceSmul_mul, inv_mul_cancel, faceSmul_one]⟩
      trans := fun ⟨γ, hγ, e⟩ ⟨δ, hδ, e'⟩ => ⟨δ * γ, Λ.mul_mem hδ hγ, by
        rw [faceSmul_mul, e, e']⟩ }

abbrev FaceQuotient (Λ : Subgroup (FreeGroup (Fin r))) : Type :=
  Quotient (faceSetoid hL Λ)

def quotientGraph (Λ : Subgroup (FreeGroup (Fin r))) : SimpleGraph (FaceQuotient hL Λ) where
  Adj x y := x ≠ y ∧ ∃ s t, Quotient.mk _ s = x ∧ Quotient.mk _ t = y ∧ (subdivisionGraph L).Adj s t
  symm := ⟨fun _ _ ⟨hne, s, t, hs, ht, h⟩ => ⟨hne.symm, t, s, ht, hs, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable (Λ : Subgroup (FreeGroup (Fin r)))

theorem mk_ne_mk_of_adj {s t : L.faces} (h : (subdivisionGraph L).Adj s t) :
    (Quotient.mk _ s : FaceQuotient hL Λ) ≠ Quotient.mk _ t := by
  intro e
  obtain ⟨γ, -, rfl⟩ := Quotient.exact e
  exact not_adj_faceSmul hL γ s h

def quotientGraphMap : 𝒜 →* RightAngledArtinGroup (quotientGraph hL Λ) :=
  RightAngledArtinGroup.map (Quotient.mk _) fun u v h =>
    ⟨mk_ne_mk_of_adj hL Λ h, u, v, rfl, rfl, h⟩

theorem quotientGraphMap_of (s : L.faces) :
    quotientGraphMap hL Λ (PresentedGroup.of s) = PresentedGroup.of (Quotient.mk _ s) :=
  RightAngledArtinGroup.map_of _ _ s

theorem quotientGraphMap_surjective : Function.Surjective (quotientGraphMap hL Λ) := by
  intro x
  induction x using PresentedGroup.induction_on with
  | H z =>
  induction z using FreeGroup.induction_on with
  | one => exact ⟨1, by rw [map_one, map_one]⟩
  | of x =>
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    exact ⟨PresentedGroup.of s, quotientGraphMap_of hL Λ s⟩
  | inv_of x ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a⁻¹, by rw [map_inv, ha, map_inv]⟩
  | mul x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩

theorem finite_faceQuotient (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [hΛ : Λ.Normal] [Λ.FiniteIndex] :
    Finite (FaceQuotient hL Λ) := by
  let F₀ : Set L.faces := ⋃ o : MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V,
    {s | o.out ∈ s.1}
  have hF₀ : F₀.Finite := Set.finite_iUnion fun o =>
    ((hloc o.out).preimage Subtype.val_injective.injOn).subset fun s hs => ⟨s.2, hs⟩
  have := hF₀.to_subtype
  refine Finite.of_surjective
    (fun x : (FreeGroup (Fin r) ⧸ Λ) × F₀ => Quotient.mk _ (faceSmul hL x.1.out x.2.1)) ?_
  intro y
  induction y using Quotient.inductionOn with
  | h s =>
  obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces s.2).1
  let γ := orbitCoordinate (Γ := FreeGroup (Fin r)) v
  have hs₀ : faceSmul hL γ⁻¹ s ∈ F₀ := Set.mem_iUnion.2 ⟨Quotient.mk _ v, by
    change (Quotient.mk _ v : MulAction.orbitRel.Quotient _ V).out ∈ γ⁻¹ • s.1
    rw [← inv_orbitCoordinate_smul v]
    exact Finset.smul_mem_smul_finset hv⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨((γ : FreeGroup (Fin r) ⧸ Λ), ⟨_, hs₀⟩), Quotient.sound ⟨γ * δ⁻¹ * γ⁻¹,
    hΛ.conj_mem _ (Λ.inv_mem δ.2) γ, ?_⟩⟩
  change faceSmul hL (γ * δ⁻¹ * γ⁻¹) (faceSmul hL ((γ : FreeGroup (Fin r) ⧸ Λ).out)
    (faceSmul hL γ⁻¹ s)) = s
  rw [hδ, ← faceSmul_mul, ← faceSmul_mul]
  convert faceSmul_one hL s using 2
  push_cast
  group

variable [Λ.Normal]

def quotientSmul (γ : FreeGroup (Fin r)) : FaceQuotient hL Λ → FaceQuotient hL Λ :=
  Quotient.map (faceSmul hL γ) fun s t ⟨δ, hδ, e⟩ =>
    ⟨γ * δ * γ⁻¹, (inferInstance : Λ.Normal).conj_mem δ hδ γ, by
      rw [← e, ← faceSmul_mul, ← faceSmul_mul, inv_mul_cancel_right]⟩

theorem quotientSmul_mk (γ : FreeGroup (Fin r)) (s : L.faces) :
    quotientSmul hL Λ γ (Quotient.mk _ s) = Quotient.mk _ (faceSmul hL γ s) :=
  rfl

theorem quotientSmul_mul (γ δ : FreeGroup (Fin r)) (x : FaceQuotient hL Λ) :
    quotientSmul hL Λ (γ * δ) x = quotientSmul hL Λ γ (quotientSmul hL Λ δ x) := by
  induction x using Quotient.inductionOn with
  | h s => exact congrArg (Quotient.mk _) (faceSmul_mul hL γ δ s)

theorem quotientSmul_one (x : FaceQuotient hL Λ) : quotientSmul hL Λ 1 x = x := by
  induction x using Quotient.inductionOn with
  | h s => exact congrArg (Quotient.mk _) (faceSmul_one hL s)

theorem quotientSmul_of_mem {γ : FreeGroup (Fin r)} (hγ : γ ∈ Λ) (x : FaceQuotient hL Λ) :
    quotientSmul hL Λ γ x = x := by
  induction x using Quotient.inductionOn with
  | h s =>
    change Quotient.mk (faceSetoid hL Λ) (faceSmul hL γ s) = Quotient.mk _ s
    exact Quotient.sound ⟨γ⁻¹, Λ.inv_mem hγ, by
      rw [← faceSmul_mul, inv_mul_cancel, faceSmul_one]⟩

theorem quotientSmul_adj (γ : FreeGroup (Fin r)) (x y : FaceQuotient hL Λ)
    (h : (quotientGraph hL Λ).Adj x y) :
    (quotientGraph hL Λ).Adj (quotientSmul hL Λ γ x) (quotientSmul hL Λ γ y) := by
  obtain ⟨hne, s, t, rfl, rfl, hst⟩ := h
  refine ⟨fun e => hne ?_, faceSmul hL γ s, faceSmul hL γ t, rfl, rfl,
    (adj_faceSmul_iff hL γ s t).2 hst⟩
  have e' := congrArg (quotientSmul hL Λ γ⁻¹) e
  rwa [← quotientSmul_mul, ← quotientSmul_mul, inv_mul_cancel, quotientSmul_one,
    quotientSmul_one] at e'

def quotientAut (γ : FreeGroup (Fin r)) :
    RightAngledArtinGroup (quotientGraph hL Λ) →* RightAngledArtinGroup (quotientGraph hL Λ) :=
  RightAngledArtinGroup.map (quotientSmul hL Λ γ) (quotientSmul_adj hL Λ γ)

theorem quotientAut_of (γ : FreeGroup (Fin r)) (x : FaceQuotient hL Λ) :
    quotientAut hL Λ γ (PresentedGroup.of x) = PresentedGroup.of (quotientSmul hL Λ γ x) :=
  RightAngledArtinGroup.map_of _ _ x

theorem quotientAut_mul (γ δ : FreeGroup (Fin r)) (a : RightAngledArtinGroup (quotientGraph hL Λ)) :
    quotientAut hL Λ (γ * δ) a = quotientAut hL Λ γ (quotientAut hL Λ δ a) := by
  have h : quotientAut hL Λ (γ * δ) = (quotientAut hL Λ γ).comp (quotientAut hL Λ δ) :=
    RightAngledArtinGroup.hom_ext fun x => by
      rw [MonoidHom.comp_apply, quotientAut_of, quotientAut_of, quotientAut_of, quotientSmul_mul]
  rw [h, MonoidHom.comp_apply]

theorem quotientAut_of_mem {γ : FreeGroup (Fin r)} (hγ : γ ∈ Λ)
    (a : RightAngledArtinGroup (quotientGraph hL Λ)) : quotientAut hL Λ γ a = a := by
  have h : quotientAut hL Λ γ = MonoidHom.id _ :=
    RightAngledArtinGroup.hom_ext fun x => by
      rw [quotientAut_of, quotientSmul_of_mem hL Λ hγ, MonoidHom.id_apply]
  rw [h, MonoidHom.id_apply]

theorem quotientAut_quotientGraphMap (γ : FreeGroup (Fin r)) (a : 𝒜) :
    quotientAut hL Λ γ (quotientGraphMap hL Λ a) =
      quotientGraphMap hL Λ (artinAction L hL γ a) := by
  have h : (quotientAut hL Λ γ).comp (quotientGraphMap hL Λ) =
      (quotientGraphMap hL Λ).comp (artinAction L hL γ).toMonoidHom :=
    RightAngledArtinGroup.hom_ext fun s => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, quotientGraphMap_of, quotientAut_of,
        MulEquiv.coe_toMonoidHom, artinAction_of, quotientGraphMap_of, quotientSmul_mk]
      rfl
  exact DFunLike.congr_fun h a

end

end B0096
