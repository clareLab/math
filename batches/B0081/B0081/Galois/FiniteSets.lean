module

public import B0081.Galois.Descent
public import B0081.Statements.Main
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Group.Action.Sum

@[expose] public noncomputable section

namespace B0081

universe u

open Module IntermediateField TensorProduct

variable {k D : Type u} [Field k] [Field D] [Algebra k D]

section Action

variable (S : Type u) [MulAction (D ≃ₐ[k] D) S]

variable (k D) in
def permutationAction : (D ≃ₐ[k] D) →* AddMonoid.End (S → D) where
  toFun g :=
    { toFun := fun f s ↦ g (f (g⁻¹ • s))
      map_zero' := funext fun _ ↦ map_zero g
      map_add' := fun f f' ↦ funext fun _ ↦ map_add g _ _ }
  map_one' := AddMonoidHom.ext fun f ↦ funext fun s ↦ by
    change (1 : D ≃ₐ[k] D) (f ((1 : D ≃ₐ[k] D)⁻¹ • s)) = f s
    rw [inv_one, one_smul, AlgEquiv.one_apply]
  map_mul' g h := AddMonoidHom.ext fun f ↦ funext fun s ↦ by
    change (g * h) (f ((g * h)⁻¹ • s)) = g (h (f (h⁻¹ • g⁻¹ • s)))
    rw [mul_inv_rev, mul_smul]
    rfl

theorem permutationAction_apply (g : D ≃ₐ[k] D) (f : S → D) (s : S) :
    permutationAction k D S g f s = g (f (g⁻¹ • s)) := rfl

theorem isSemilinear_permutationAction : IsSemilinear (permutationAction k D S) := by
  intro g c f
  funext s
  simp only [permutationAction_apply, Pi.smul_apply, smul_eq_mul, map_mul]

theorem mem_invariants_permutationAction_iff (f : S → D) :
    f ∈ invariants (permutationAction k D S) ⊤ ↔ f ∈ equivariantMaps k D S := by
  constructor
  · intro hf g s
    have := congrFun (hf g (Subgroup.mem_top g)) (g • s)
    rw [permutationAction_apply, inv_smul_smul] at this
    exact this.symm
  · intro hf g _
    funext s
    rw [permutationAction_apply, ← hf, smul_inv_smul]

variable [FiniteDimensional k D] [IsGalois k D]

theorem toSubmodule_equivariantMaps :
    Subalgebra.toSubmodule (equivariantMaps k D S) =
      invariantSubmodule (permutationAction k D S) ⊤ k (isSemilinear_permutationAction S)
        isFixedField_top := by
  ext f
  exact (mem_invariants_permutationAction_iff S f).symm

omit [FiniteDimensional k D] [IsGalois k D] in
theorem coe_equivariantMaps :
    (equivariantMaps k D S : Set (S → D)) = invariants (permutationAction k D S) ⊤ := by
  ext f
  exact (mem_invariants_permutationAction_iff S f).symm

theorem span_equivariantMaps :
    Submodule.span D (equivariantMaps k D S : Set (S → D)) = ⊤ := by
  rw [coe_equivariantMaps]
  exact span_invariants_eq_top (isSemilinear_permutationAction S) isFixedField_top

theorem finrank_equivariantMaps [Finite S] :
    finrank k (equivariantMaps k D S) = Nat.card S := by
  have := Fintype.ofFinite S
  rw [← Subalgebra.finrank_toSubmodule, toSubmodule_equivariantMaps,
    finrank_invariantSubmodule, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem eq_equivariantMaps_of_span_eq_top (W : Submodule k (S → D))
    (hW : (W : Set (S → D)) ⊆ equivariantMaps k D S)
    (htop : Submodule.span D (W : Set (S → D)) = ⊤) :
    W = Subalgebra.toSubmodule (equivariantMaps k D S) := by
  rw [toSubmodule_equivariantMaps]
  exact eq_invariantSubmodule_of_span_eq_top _ _ W (hW.trans (coe_equivariantMaps S).le) htop

end Action

section Constructions

variable (k D) (S T : Type u) [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T]

def equivariantMapsCongr (e : S ≃ T) (he : ∀ (g : D ≃ₐ[k] D) (s : S), e (g • s) = g • e s) :
    equivariantMaps k D S ≃ₐ[k] equivariantMaps k D T where
  toFun f := ⟨f.1 ∘ e.symm, fun g t ↦ by
    have : e.symm (g • t) = g • e.symm t := by
      apply e.injective
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, this, f.2 g]⟩
  invFun f := ⟨f.1 ∘ e, fun g s ↦ by simp only [Function.comp_apply, he, f.2 g]⟩
  left_inv f := Subtype.ext (funext fun s ↦ by simp)
  right_inv f := Subtype.ext (funext fun t ↦ by simp)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def equivariantMapsSumEquiv :
    equivariantMaps k D (S ⊕ T) ≃ₐ[k] equivariantMaps k D S × equivariantMaps k D T where
  toFun f := (⟨f.1 ∘ Sum.inl, fun g s ↦ by
      simp only [Function.comp_apply, ← f.2 g, Sum.smul_inl]⟩,
    ⟨f.1 ∘ Sum.inr, fun g t ↦ by simp only [Function.comp_apply, ← f.2 g, Sum.smul_inr]⟩)
  invFun f := ⟨Sum.elim f.1.1 f.2.1, fun g x ↦ by
    rcases x with s | t
    · rw [Sum.smul_inl, Sum.elim_inl, Sum.elim_inl, f.1.2 g]
    · rw [Sum.smul_inr, Sum.elim_inr, Sum.elim_inr, f.2.2 g]⟩
  left_inv f := Subtype.ext (funext fun x ↦ by rcases x with s | t <;> rfl)
  right_inv f := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def equivariantMapsUnique [Unique S] [FiniteDimensional k D] [IsGalois k D] :
    equivariantMaps k D S ≃ₐ[k] k :=
  AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId k (equivariantMaps k D S)) (by
    constructor
    · intro a b h
      have := congrFun (congrArg Subtype.val h) default
      exact (algebraMap k D).injective this
    · intro f
      have hfix : ∀ g : D ≃ₐ[k] D, g (f.1 default) = f.1 default := fun g ↦ by
        rw [← f.2 g, Subsingleton.elim (g • default) default]
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (f.1 default)).mpr hfix
      refine ⟨a, Subtype.ext (funext fun s ↦ ?_)⟩
      rw [Subsingleton.elim s default]
      exact ha)

def equivariantMapsFst : equivariantMaps k D S →ₐ[k] equivariantMaps k D (S × T) where
  toFun f := ⟨fun p ↦ f.1 p.1, fun g p ↦ f.2 g p.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def equivariantMapsSnd : equivariantMaps k D T →ₐ[k] equivariantMaps k D (S × T) where
  toFun f := ⟨fun p ↦ f.1 p.2, fun g p ↦ f.2 g p.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def equivariantMapsTensorMap :
    equivariantMaps k D S ⊗[k] equivariantMaps k D T →ₐ[k] equivariantMaps k D (S × T) :=
  Algebra.TensorProduct.productMap (equivariantMapsFst k D S T) (equivariantMapsSnd k D S T)

theorem equivariantMapsTensorMap_tmul (f : equivariantMaps k D S)
    (f' : equivariantMaps k D T) (p : S × T) :
    (equivariantMapsTensorMap k D S T (f ⊗ₜ f')).1 p = f.1 p.1 * f'.1 p.2 := by
  simp [equivariantMapsTensorMap]
  rfl

variable [FiniteDimensional k D] [IsGalois k D] [Finite S] [Finite T]

theorem equivariantMapsTensorMap_surjective :
    Function.Surjective (equivariantMapsTensorMap k D S T) := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  let μ := (equivariantMapsTensorMap k D S T).toLinearMap
  let W : Submodule k (S × T → D) :=
    (LinearMap.range μ).map (equivariantMaps k D (S × T)).val.toLinearMap
  have hW : (W : Set (S × T → D)) ⊆ equivariantMaps k D (S × T) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  let β : (S → D) →ₗ[D] (T → D) →ₗ[D] (S × T → D) :=
    LinearMap.mk₂ D (fun a b p ↦ a p.1 * b p.2)
      (fun a a' b ↦ funext fun p ↦ by simp [add_mul])
      (fun c a b ↦ funext fun p ↦ by simp [mul_assoc])
      (fun a b b' ↦ funext fun p ↦ by simp [mul_add])
      (fun c a b ↦ funext fun p ↦ by simp [mul_left_comm])
  have himage : Set.image2 (fun a b ↦ β a b) (equivariantMaps k D S : Set (S → D))
      (equivariantMaps k D T : Set (T → D)) ⊆ W := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨equivariantMapsTensorMap k D S T (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩),
      LinearMap.mem_range_self μ (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩), ?_⟩
    funext p
    exact equivariantMapsTensorMap_tmul k D S T _ _ p
  have hspan : Submodule.span D (W : Set (S × T → D)) = ⊤ := by
    have h1 := Submodule.map₂_span_span D β (equivariantMaps k D S : Set (S → D))
      (equivariantMaps k D T : Set (T → D))
    rw [span_equivariantMaps, span_equivariantMaps] at h1
    have h2 : Submodule.map₂ β ⊤ ⊤ ≤ Submodule.span D (W : Set (S × T → D)) := by
      rw [h1]
      exact Submodule.span_mono himage
    refine eq_top_iff.mpr fun F _ ↦ ?_
    rw [← Finset.univ_sum_single F]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have : Pi.single p (F p) = F p • β (Pi.single p.1 1) (Pi.single p.2 1) := by
      funext q
      simp only [β, LinearMap.mk₂_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Prod.ext_iff]
      split_ifs <;> simp_all
    rw [this]
    exact Submodule.smul_mem _ _
      (h2 (Submodule.apply_mem_map₂ β Submodule.mem_top Submodule.mem_top))
  have hWeq := eq_equivariantMaps_of_span_eq_top (S × T) W hW hspan
  intro f
  have : f.1 ∈ W := by rw [hWeq]; exact f.2
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := this
  exact ⟨x, Subtype.ext hx⟩

theorem finrank_tensorProduct_equivariantMaps :
    finrank k (equivariantMaps k D S ⊗[k] equivariantMaps k D T) =
      finrank k (equivariantMaps k D (S × T)) := by
  rw [Module.finrank_tensorProduct, finrank_equivariantMaps, finrank_equivariantMaps,
    finrank_equivariantMaps, Nat.card_prod]

theorem equivariantMapsTensorMap_injective :
    Function.Injective (equivariantMapsTensorMap k D S T) := by
  let : AddCommGroup (equivariantMaps k D S ⊗[k] equivariantMaps k D T) :=
    TensorProduct.addCommGroup
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (equivariantMapsTensorMap k D S T).toLinearMap)
    (finrank_tensorProduct_equivariantMaps k D S T)).mpr
    (equivariantMapsTensorMap_surjective k D S T)

def equivariantMapsProdEquiv :
    equivariantMaps k D S ⊗[k] equivariantMaps k D T ≃ₐ[k] equivariantMaps k D (S × T) :=
  AlgEquiv.ofBijective (equivariantMapsTensorMap k D S T)
    ⟨fun _ _ h ↦ equivariantMapsTensorMap_injective k D S T h,
      equivariantMapsTensorMap_surjective k D S T⟩

end Constructions

end B0081
