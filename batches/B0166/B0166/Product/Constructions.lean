module

public import B0166.Product.Power
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

noncomputable section

namespace B0166

open Module

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

theorem commAssoc_of_surjective (μ : BilinearProduct R A) (ν : BilinearProduct R B)
    (φ : A →ₗ[R] B) (hφ : ∀ x y, φ (μ x y) = ν (φ x) (φ y)) (hs : Function.Surjective φ)
    (h : IsCommAssocProduct μ) : IsCommAssocProduct ν := by
  refine ⟨fun x y z => ?_, fun x y => ?_⟩
  · obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    obtain ⟨z, rfl⟩ := hs z
    rw [← hφ, ← hφ, ← hφ, ← hφ, h.1]
  · obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [← hφ, ← hφ, h.2]

theorem commAssoc_of_injective (μ : BilinearProduct R A) (ν : BilinearProduct R B)
    (φ : A →ₗ[R] B) (hφ : ∀ x y, φ (μ x y) = ν (φ x) (φ y)) (hi : Function.Injective φ)
    (h : IsCommAssocProduct ν) : IsCommAssocProduct μ :=
  ⟨fun x y z => hi (by rw [hφ, hφ, hφ, hφ, h.1]), fun x y => hi (by rw [hφ, hφ, h.2])⟩

def transportProduct (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) : BilinearProduct R B :=
  (μ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap

theorem transportProduct_apply (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) (x y : B) :
    transportProduct e μ x y = e (μ (e.symm x) (e.symm y)) := rfl

theorem transportProduct_map (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) (x y : A) :
    e (μ x y) = transportProduct e μ (e x) (e y) := by
  simp [transportProduct_apply]

theorem transport_commAssoc (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) (h : IsCommAssocProduct μ) :
    IsCommAssocProduct (transportProduct e μ) :=
  commAssoc_of_surjective μ _ e.toLinearMap (transportProduct_map e μ) e.surjective h

theorem transport_productsVanish (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) {k : ℕ}
    (h : ProductsVanish (binaryProduct μ) k) :
    ProductsVanish (binaryProduct (transportProduct e μ)) k :=
  productsVanish_of_surjective _ _ e (transportProduct_map e μ) e.map_zero e.surjective h

theorem transport_power (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) (n : ℕ) (x : A) :
    e (power μ n x) = power (transportProduct e μ) n (e x) :=
  power_map μ _ e (transportProduct_map e μ) n x

theorem transport_nonzeroPowers (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) (n : ℕ)
    (V : Submodule R A) (h : NonzeroPowers μ n V) :
    NonzeroPowers (transportProduct e μ) n (V.map e.toLinearMap) := by
  rintro _ ⟨v, hv, rfl⟩ hne
  have hv0 : v ≠ 0 := by rintro rfl; simp at hne
  simp only [LinearEquiv.coe_coe, ← transport_power, ne_eq, LinearEquiv.map_eq_zero_iff]
  exact h v hv hv0

theorem transport_consistsOfPowers (e : A ≃ₗ[R] B) (μ : BilinearProduct R A) (n : ℕ)
    (W : Submodule R A) (h : ConsistsOfPowers μ n W) :
    ConsistsOfPowers (transportProduct e μ) n (W.map e.toLinearMap) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, hr⟩ := h w hw
  exact ⟨e r, by rw [← transport_power, hr]; rfl⟩

section Restrict

variable (μ : BilinearProduct R A) (W : Submodule R A) (hW : ∀ x ∈ W, ∀ y ∈ W, μ x y ∈ W)

def restrictProduct : BilinearProduct R W :=
  LinearMap.mk₂ R (fun x y => ⟨μ x y, hW x x.2 y y.2⟩)
    (fun x x' y => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))

theorem restrictProduct_val (x y : W) : (restrictProduct μ W hW x y).val = μ x y := rfl

theorem restrict_map (x y : W) :
    W.subtype (restrictProduct μ W hW x y) = μ (W.subtype x) (W.subtype y) := rfl

theorem restrict_power (n : ℕ) (x : W) :
    (power (restrictProduct μ W hW) n x).val = power μ n x.val :=
  power_map _ μ W.subtype (restrict_map μ W hW) n x

theorem restrict_commAssoc (h : IsCommAssocProduct μ) :
    IsCommAssocProduct (restrictProduct μ W hW) :=
  commAssoc_of_injective _ μ W.subtype (restrict_map μ W hW) Subtype.val_injective h

theorem restrict_productsVanish {k : ℕ} (h : ProductsVanish (binaryProduct μ) k) :
    ProductsVanish (binaryProduct (restrictProduct μ W hW)) k :=
  productsVanish_of_injective _ _ W.subtype (restrict_map μ W hW) rfl Subtype.val_injective h

end Restrict

section Quotient

variable (μ : BilinearProduct R A) (I : Submodule R A)

def quotientLeft (hI : ∀ x, ∀ y ∈ I, μ x y ∈ I) (x : A) : A ⧸ I →ₗ[R] A ⧸ I :=
  I.liftQ (I.mkQ ∘ₗ μ x) (fun y hy => by simpa using hI x y hy)

theorem quotientLeft_mk (hI : ∀ x, ∀ y ∈ I, μ x y ∈ I) (x y : A) :
    quotientLeft μ I hI x (Submodule.Quotient.mk y) = Submodule.Quotient.mk (μ x y) := rfl

def quotientLeftMap (hI : ∀ x, ∀ y ∈ I, μ x y ∈ I) : A →ₗ[R] A ⧸ I →ₗ[R] A ⧸ I where
  toFun := quotientLeft μ I hI
  map_add' x x' := by
    refine Submodule.linearMap_qext I (LinearMap.ext fun y => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.add_apply, quotientLeft_mk,
      map_add, Submodule.Quotient.mk_add]
  map_smul' c x := by
    refine Submodule.linearMap_qext I (LinearMap.ext fun y => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply, quotientLeft_mk,
      map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul, RingHom.id_apply]

def quotientProduct (hI : ∀ x, ∀ y ∈ I, μ x y ∈ I) (hc : ∀ x y, μ x y = μ y x) :
    BilinearProduct R (A ⧸ I) :=
  I.liftQ (quotientLeftMap μ I hI) (fun x hx => by
    rw [LinearMap.mem_ker]
    refine Submodule.linearMap_qext I (LinearMap.ext fun y => ?_)
    show quotientLeft μ I hI x (Submodule.Quotient.mk y) = 0
    rw [quotientLeft_mk, Submodule.Quotient.mk_eq_zero, hc]
    exact hI y x hx)

variable (hI : ∀ x, ∀ y ∈ I, μ x y ∈ I) (hc : ∀ x y, μ x y = μ y x)

theorem quotientProduct_mk (x y : A) :
    quotientProduct μ I hI hc (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (μ x y) := rfl

theorem quotient_map (x y : A) :
    I.mkQ (μ x y) = quotientProduct μ I hI hc (I.mkQ x) (I.mkQ y) := rfl

theorem quotient_power (n : ℕ) (x : A) :
    I.mkQ (power μ n x) = power (quotientProduct μ I hI hc) n (I.mkQ x) :=
  power_map μ _ I.mkQ (quotient_map μ I hI hc) n x

theorem quotient_commAssoc (h : IsCommAssocProduct μ) :
    IsCommAssocProduct (quotientProduct μ I hI hc) :=
  commAssoc_of_surjective μ _ I.mkQ (quotient_map μ I hI hc) (Submodule.mkQ_surjective I) h

theorem quotient_productsVanish {k : ℕ} (h : ProductsVanish (binaryProduct μ) k) :
    ProductsVanish (binaryProduct (quotientProduct μ I hI hc)) k :=
  productsVanish_of_surjective _ _ I.mkQ (quotient_map μ I hI hc) (map_zero _)
    (Submodule.mkQ_surjective I) h

end Quotient

end B0166
