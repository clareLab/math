module

public import B0163.Subspace.ProjectiveAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

namespace B0163

open Module

variable {k : Type*} [Field k]

theorem exists_linearEquiv_eq_on {X Y : Type*} [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (X₀ : Submodule k X) (j : X₀ →ₗ[k] Y) (hj : Function.Injective j)
    (h : finrank k X = finrank k Y) : ∃ e : X ≃ₗ[k] Y, ∀ x : X₀, e x = j x := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl X₀
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range j)
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_add_eq_of_isCompl hD
  have h3 : finrank k (LinearMap.range j) = finrank k X₀ := LinearMap.finrank_range_of_inj hj
  let e₁ : X₀ ≃ₗ[k] LinearMap.range j := LinearEquiv.ofInjective j hj
  let e₂ : C ≃ₗ[k] D := LinearEquiv.ofFinrankEq C D (by omega)
  refine ⟨(Submodule.prodEquivOfIsCompl X₀ C hC).symm.trans
    ((e₁.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl _ D hD)), fun x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.prodEquivOfIsCompl_symm_apply_left, LinearEquiv.prodCongr_apply, map_zero,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
  rfl

theorem finrank_range_le_of_eq_zero {X Y : Type*} [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] [AddCommGroup Y] [Module k Y] (φ : X →ₗ[k] Y) (X₀ : Submodule k X)
    (h : ∀ x ∈ X₀, φ x = 0) : finrank k (LinearMap.range φ) ≤ finrank k X - finrank k X₀ := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := Submodule.finrank_mono (show X₀ ≤ LinearMap.ker φ from fun x hx => h x hx)
  omega

theorem finrank_range_add_le {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [FiniteDimensional k Y] (A B : X →ₗ[k] Y) :
    finrank k (LinearMap.range (A + B)) ≤
      finrank k (LinearMap.range A) + finrank k (LinearMap.range B) :=
  (Submodule.finrank_mono (LinearMap.range_add_le A B)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem finrank_range_sub_le {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [FiniteDimensional k Y] (A B : X →ₗ[k] Y) :
    finrank k (LinearMap.range (A - B)) ≤
      finrank k (LinearMap.range A) + finrank k (LinearMap.range B) := by
  rw [sub_eq_add_neg]
  refine (finrank_range_add_le A (-B)).trans ?_
  rw [LinearMap.range_neg]

theorem finrank_range_comp_le_left {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [FiniteDimensional k Y] [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (A : Y →ₗ[k] Z) (B : X →ₗ[k] Y) :
    finrank k (LinearMap.range (A ∘ₗ B)) ≤ finrank k (LinearMap.range B) := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le A _

theorem finrank_range_comp_le_right {X Y Z : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (A : Y →ₗ[k] Z) (B : X →ₗ[k] Y) :
    finrank k (LinearMap.range (A ∘ₗ B)) ≤ finrank k (LinearMap.range A) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range B A)

theorem finrank_range_comp_of_injective {X Y Z : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] [AddCommGroup Z] [Module k Z]
    (A : Y →ₗ[k] Z) (hA : Function.Injective A) (B : X →ₗ[k] Y) :
    finrank k (LinearMap.range (A ∘ₗ B)) = finrank k (LinearMap.range B) := by
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective A hA _).finrank_eq.symm

variable {Γ V X : Type*} [Group Γ] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]

omit [FiniteDimensional k V] in
theorem map_eq_of_invariant (π : Γ →* (V ≃ₗ[k] V)) (L : Submodule k V)
    (hL : ∀ g, ∀ x ∈ L, π g x ∈ L) (g : Γ) : L.map (π g : V →ₗ[k] V) = L := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hL g y hy
  · refine ⟨π g⁻¹ x, hL g⁻¹ x hx, ?_⟩
    show π g (π g⁻¹ x) = x
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl

theorem exists_hom_of_intertwiner (π : Γ →* (V ≃ₗ[k] V)) (a R : ℕ)
    (hext : ∀ L₀ L : Submodule k V, (∀ g, ∀ x ∈ L₀, π g x ∈ L₀) → (∀ g, ∀ x ∈ L, π g x ∈ L) →
      L₀ < L → ∃ M : Submodule k V, (∀ g, ∀ x ∈ M, π g x ∈ M) ∧ L₀ < M ∧ M ≤ L ∧
        finrank k M ≤ finrank k L₀ + a)
    (F : Γ → X →ₗ[k] X) (J : X →ₗ[k] V) (hJ : Function.Injective J)
    (hF : ∀ g, finrank k (LinearMap.range ((π g : V →ₗ[k] V) ∘ₗ J - J ∘ₗ F g)) ≤ R) :
    ∃ ρ : Γ →* (X ≃ₗ[k] X),
      ∀ g, finrank k (LinearMap.range ((ρ g : X →ₗ[k] X) - F g)) ≤ 9 * R + 2 * a := by
  classical
  set d := finrank k X with hd
  set W := LinearMap.range J with hWdef
  have hWd : finrank k W = d := LinearMap.finrank_range_of_inj hJ
  have hW : ∀ g, finrank k W - finrank k ↥(W ⊓ W.map (π g : V →ₗ[k] V)) ≤ R := by
    intro g
    set E := (π g : V →ₗ[k] V) ∘ₗ J - J ∘ₗ F g with hE
    have hrn := LinearMap.finrank_range_add_finrank_ker E
    have hsub : (LinearMap.ker E).map ((π g : V →ₗ[k] V) ∘ₗ J) ≤
        W ⊓ W.map (π g : V →ₗ[k] V) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : π g (J x) = J (F g x) := by
        have h0 := LinearMap.mem_ker.1 hx
        rw [hE, LinearMap.sub_apply, sub_eq_zero] at h0
        simpa using h0
      refine ⟨?_, ?_⟩
      · show π g (J x) ∈ W
        rw [hx']
        exact LinearMap.mem_range_self J _
      · exact ⟨J x, LinearMap.mem_range_self J x, rfl⟩
    have hinj : Function.Injective ((π g : V →ₗ[k] V) ∘ₗ J) := (π g).injective.comp hJ
    have h1 := Submodule.finrank_mono hsub
    rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at h1
    have h2 : finrank k (LinearMap.range E) ≤ R := hF g
    omega
  obtain ⟨L, hLinv, hL⟩ := almost_invariant_subspace k V Γ (fun g => π g)
    (fun g h => ⟨1, one_ne_zero, fun x => by rw [one_smul, map_mul]; rfl⟩) W R hW
  have hLi : ∀ g, ∀ x ∈ L, π g x ∈ L := fun g x hx => by
    rw [← hLinv g]
    exact Submodule.mem_map_of_mem hx
  obtain ⟨L₀, hL₀i, hL₀L, hL₀d, hL₀⟩ : ∃ L₀ : Submodule k V, (∀ g, ∀ x ∈ L₀, π g x ∈ L₀) ∧
      L₀ ≤ L ∧ finrank k L₀ ≤ d ∧ finrank k L ≤ finrank k L₀ + (finrank k L - d) + a := by
    by_cases hLd : finrank k L ≤ d
    · exact ⟨L, hLi, le_rfl, hLd, by omega⟩
    · rw [not_le] at hLd
      let P : ℕ → Prop := fun n => ∃ L₀ : Submodule k V, (∀ g, ∀ x ∈ L₀, π g x ∈ L₀) ∧
        L₀ ≤ L ∧ finrank k L₀ = n
      have hP0 : P 0 := ⟨⊥, fun g x hx => by
        rw [Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero], bot_le, finrank_bot k V⟩
      have hspec : ∃ L₀ : Submodule k V, (∀ g, ∀ x ∈ L₀, π g x ∈ L₀) ∧ L₀ ≤ L ∧
          finrank k L₀ = Nat.findGreatest P d :=
        Nat.findGreatest_spec (P := P) (Nat.zero_le d) hP0
      obtain ⟨L₀, h1, h2, h3⟩ := hspec
      have h4 : Nat.findGreatest P d ≤ d := Nat.findGreatest_le d
      refine ⟨L₀, h1, h2, by omega, ?_⟩
      by_contra hcon
      have hlt : L₀ < L := lt_of_le_of_ne h2 fun h => by
        rw [h] at h3
        omega
      obtain ⟨M, hM1, hM2, hM3, hM4⟩ := hext L₀ L h1 hLi hlt
      have hMd : finrank k M ≤ d := by omega
      have h5 : finrank k M ≤ Nat.findGreatest P d :=
        Nat.le_findGreatest (P := P) hMd ⟨M, hM1, hM3, rfl⟩
      have h6 := Submodule.finrank_lt_finrank_of_lt hM2
      omega
  have hInter : finrank k ↥(W ⊓ L) + finrank k L₀ ≤ finrank k ↥(W ⊓ L₀) + finrank k L := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ L) L₀
    have h2 : (W ⊓ L) ⊓ L₀ = W ⊓ L₀ := by
      rw [inf_assoc, inf_eq_right.2 hL₀L]
    have h3 := Submodule.finrank_mono (sup_le inf_le_right hL₀L : W ⊓ L ⊔ L₀ ≤ L)
    rw [h2] at h1
    omega
  have hWL1 := Submodule.finrank_mono (inf_le_left : W ⊓ L ≤ W)
  have hWL2 := Submodule.finrank_mono (inf_le_right : W ⊓ L ≤ L)
  set ℓ := finrank k L₀ with hℓ
  let Y := L₀ × (Fin (d - ℓ) → k)
  have hY : finrank k Y = d := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  set X₀ := L₀.comap J with hX₀
  have hX₀d : finrank k X₀ = finrank k ↥(W ⊓ L₀) := by
    rw [(Submodule.equivMapOfInjective J hJ X₀).finrank_eq, hX₀, Submodule.map_comap_eq]
  let j : X₀ →ₗ[k] Y := LinearMap.prod (LinearMap.codRestrict L₀ (J ∘ₗ X₀.subtype)
    fun x => x.2) 0
  have hj : Function.Injective j := fun x y h => by
    have h1 := congrArg (fun z : Y => (z.1 : V)) h
    exact Subtype.ext (hJ h1)
  obtain ⟨e, he⟩ := exists_linearEquiv_eq_on X₀ j hj hY.symm
  let π₀ : Γ → (L₀ ≃ₗ[k] L₀) := fun g =>
    (π g).ofSubmodules L₀ L₀ (map_eq_of_invariant π L₀ hL₀i g)
  have hπ₀ : ∀ g (y : L₀), (π₀ g y : V) = π g y := fun g y => rfl
  let πY : Γ → (Y ≃ₗ[k] Y) := fun g => (π₀ g).prodCongr (LinearEquiv.refl k _)
  have hπY : ∀ g h (y : Y), πY (g * h) y = πY g (πY h y) := by
    intro g h y
    refine Prod.ext (Subtype.ext ?_) rfl
    show π (g * h) y.1 = π g (π h y.1)
    rw [map_mul]
    rfl
  have hπY1 : ∀ y : Y, πY 1 y = y := by
    intro y
    refine Prod.ext (Subtype.ext ?_) rfl
    show π 1 y.1 = y.1
    rw [map_one]
    rfl
  let ρ : Γ →* (X ≃ₗ[k] X) :=
    { toFun := fun g => e.trans ((πY g).trans e.symm)
      map_one' := LinearEquiv.ext fun x => by
        show e.symm (πY 1 (e x)) = x
        rw [hπY1, LinearEquiv.symm_apply_apply]
      map_mul' := fun g h => LinearEquiv.ext fun x => by
        show e.symm (πY (g * h) (e x)) = e.symm (πY g (e (e.symm (πY h (e x)))))
        rw [LinearEquiv.apply_symm_apply, hπY] }
  have hρ : ∀ g x, ρ g x = e.symm (πY g (e x)) := fun g x => rfl
  refine ⟨ρ, fun g => ?_⟩
  let ι : Y →ₗ[k] V × (Fin (d - ℓ) → k) := LinearMap.prodMap L₀.subtype LinearMap.id
  have hι : Function.Injective ι := fun y z h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  let G : X →ₗ[k] V × (Fin (d - ℓ) → k) := ι ∘ₗ (e : X →ₗ[k] Y)
  have hG : Function.Injective G := hι.comp e.injective
  let Ĵ : X →ₗ[k] V × (Fin (d - ℓ) → k) := LinearMap.prod J 0
  let P : V × (Fin (d - ℓ) → k) →ₗ[k] V × (Fin (d - ℓ) → k) :=
    LinearMap.prodMap (π g : V →ₗ[k] V) LinearMap.id
  have hGρ : G ∘ₗ ((ρ g : X →ₗ[k] X) - F g) =
      (P ∘ₗ (G - Ĵ) - (G - Ĵ) ∘ₗ F g) + (P ∘ₗ Ĵ - Ĵ ∘ₗ F g) := by
    have h1 : G ∘ₗ (ρ g : X →ₗ[k] X) = P ∘ₗ G := by
      refine LinearMap.ext fun x => ?_
      show ι (e (ρ g x)) = P (ι (e x))
      rw [hρ, LinearEquiv.apply_symm_apply]
      rfl
    rw [LinearMap.comp_sub, h1, LinearMap.comp_sub, LinearMap.sub_comp]
    abel
  have hGJ : finrank k (LinearMap.range (G - Ĵ)) ≤ d - finrank k X₀ := by
    refine finrank_range_le_of_eq_zero _ X₀ fun x hx => ?_
    rw [LinearMap.sub_apply, sub_eq_zero]
    show ι (e x) = Ĵ x
    have := he ⟨x, hx⟩
    rw [this]
    rfl
  have hPJ : P ∘ₗ Ĵ - Ĵ ∘ₗ F g = LinearMap.inl k V (Fin (d - ℓ) → k) ∘ₗ
      ((π g : V →ₗ[k] V) ∘ₗ J - J ∘ₗ F g) := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp [P, Ĵ]
    · simp [P, Ĵ]
  have hrank : finrank k (LinearMap.range ((ρ g : X →ₗ[k] X) - F g)) =
      finrank k (LinearMap.range (G ∘ₗ ((ρ g : X →ₗ[k] X) - F g))) :=
    (finrank_range_comp_of_injective G hG _).symm
  rw [hrank, hGρ]
  have e1 := finrank_range_add_le (P ∘ₗ (G - Ĵ) - (G - Ĵ) ∘ₗ F g)
    (P ∘ₗ Ĵ - Ĵ ∘ₗ F g)
  have e2 := finrank_range_sub_le (P ∘ₗ (G - Ĵ)) ((G - Ĵ) ∘ₗ F g)
  have e3 := finrank_range_comp_le_left P (G - Ĵ)
  have e4 := finrank_range_comp_le_right (G - Ĵ) (F g)
  have e5 : finrank k (LinearMap.range (P ∘ₗ Ĵ - Ĵ ∘ₗ F g)) ≤ R := by
    rw [hPJ, finrank_range_comp_of_injective _ LinearMap.inl_injective]
    exact hF g
  omega

end B0163
