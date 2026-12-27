module

public import B0163.VirtuallyAbelian.Main
public import B0163.Subspace.Equivariant
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

namespace B0163

open Module Matrix

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem eq_of_trivial_on_irreducible [CharZero k] (τ : Γ →* (V ≃ₗ[k] V)) (hτ : Finite τ.range)
    (γ : Γ)
    (h : ∀ U : Submodule k V, (∀ g, ∀ x ∈ U, τ g x ∈ U) →
      (∀ S ≤ U, (∀ g, ∀ x ∈ S, τ g x ∈ S) → S = ⊥ ∨ S = U) → ∀ x ∈ U, τ γ x = x) :
    ∀ x, τ γ x = x := by
  classical
  have : Fintype τ.range := Fintype.ofFinite _
  let τ' : τ.range → V ≃ₗ[k] V := Subtype.val
  have hR : IsAveragingSet τ' Finset.univ := by
    refine ⟨?_, fun g => ?_⟩
    · exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (Finset.mem_univ 1))
    · refine ⟨{ toFun := fun x => ⟨g * x.1, Finset.mem_univ _⟩
                invFun := fun x => ⟨g⁻¹ * x.1, Finset.mem_univ _⟩
                left_inv := fun x => by simp
                right_inv := fun x => by simp }, fun x => ⟨1, one_ne_zero, fun v => ?_⟩⟩
      rw [one_smul]
      rfl
  have hinv : ∀ S : Submodule k V, (∀ g, ∀ x ∈ S, τ g x ∈ S) →
      ∀ g, S.map (τ' g : V →ₗ[k] V) ≤ S := by
    rintro S hS ⟨_, g, rfl⟩ _ ⟨x, hx, rfl⟩
    exact hS g x hx
  have key : ∀ n, ∀ S : Submodule k V, (∀ g, ∀ x ∈ S, τ g x ∈ S) → finrank k S = n →
      ∀ x ∈ S, τ γ x = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hSn x hx
      by_cases hS0 : S = ⊥
      · rw [hS0, Submodule.mem_bot] at hx
        rw [hx, map_zero]
      let P : ℕ → Prop := fun m => ∃ U : Submodule k V, U ≤ S ∧ U ≠ ⊥ ∧
        (∀ g, ∀ x ∈ U, τ g x ∈ U) ∧ finrank k U = m
      have hP : ∃ m, P m := ⟨_, S, le_rfl, hS0, hS, rfl⟩
      have hspec : ∃ U : Submodule k V, U ≤ S ∧ U ≠ ⊥ ∧ (∀ g, ∀ x ∈ U, τ g x ∈ U) ∧
          finrank k U = Nat.find hP := Nat.find_spec hP
      obtain ⟨U, hUS, hU0, hUi, hUm⟩ := hspec
      have hirr : ∀ S' ≤ U, (∀ g, ∀ x ∈ S', τ g x ∈ S') → S' = ⊥ ∨ S' = U := by
        intro S' hS'U hS'i
        by_cases hS'0 : S' = ⊥
        · exact Or.inl hS'0
        · refine Or.inr (Submodule.eq_of_le_of_finrank_le hS'U ?_)
          rw [hUm]
          exact Nat.find_min' hP ⟨S', hS'U.trans hUS, hS'0, hS'i, rfl⟩
      obtain ⟨S'', hS''i, hinf, hsup⟩ := hR.exists_invariant_compl (hinv S hS) (hinv U hUi) hUS
      have hS''i' : ∀ g, ∀ x ∈ S'', τ g x ∈ S'' := fun g x hx =>
        hS''i ⟨τ g, g, rfl⟩ (Submodule.mem_map_of_mem hx)
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U S''
      rw [hsup, hinf, finrank_bot] at hdim
      have hUpos : 0 < finrank k U :=
        Nat.pos_of_ne_zero fun h0 => hU0 (Submodule.finrank_eq_zero.1 h0)
      have hS''lt : finrank k S'' < n := by omega
      rw [← hsup] at hx
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add, h U hUi hirr u hu, ih _ hS''lt S'' hS''i' rfl w hw]
  intro x
  exact key _ ⊤ (fun _ _ _ => Submodule.mem_top) rfl x Submodule.mem_top

theorem exists_matrix_representation_of_irreducible (τ : Γ →* (V ≃ₗ[k] V))
    (hτ : Finite τ.range) (U : Submodule k V) (hU : ∀ g, ∀ x ∈ U, τ g x ∈ U)
    (hirr : ∀ S ≤ U, (∀ g, ∀ x ∈ S, τ g x ∈ S) → S = ⊥ ∨ S = U) :
    ∃ π : Γ →* GL (Fin (finrank k U)) k, Finite π.range ∧
      (∀ S : Submodule k (Fin (finrank k U) → k),
        (∀ g, S.map (toLin' (π g : Matrix (Fin (finrank k U)) (Fin (finrank k U)) k)) ≤ S) →
          S = ⊥ ∨ S = ⊤) ∧
      ∀ γ, π γ = 1 → ∀ x ∈ U, τ γ x = x := by
  classical
  set D := finrank k U
  let eU : U ≃ₗ[k] (Fin D → k) := (Module.finBasis k U).equivFun
  let τU : Γ → (U ≃ₗ[k] U) := fun g => (τ g).ofSubmodules U U (map_eq_of_invariant τ U hU g)
  have hτU : ∀ g (u : U), (τU g u : V) = τ g u := fun g u => rfl
  let ρ : Γ →* ((Fin D → k) ≃ₗ[k] (Fin D → k)) :=
    { toFun := fun g => eU.symm.trans ((τU g).trans eU)
      map_one' := LinearEquiv.ext fun v => by
        show eU (τU 1 (eU.symm v)) = v
        have : τU 1 (eU.symm v) = eU.symm v := Subtype.ext (by rw [hτU, map_one]; rfl)
        rw [this, LinearEquiv.apply_symm_apply]
      map_mul' := fun g h => LinearEquiv.ext fun v => by
        show eU (τU (g * h) (eU.symm v)) = eU (τU g (eU.symm (eU (τU h (eU.symm v)))))
        rw [LinearEquiv.symm_apply_apply]
        congr 1
        apply Subtype.ext
        rw [hτU, hτU, hτU, map_mul]
        rfl }
  have hρ : ∀ g v, ρ g v = eU (τU g (eU.symm v)) := fun g v => rfl
  have hdet : ∀ g g', τ g = τ g' → ρ g = ρ g' := by
    intro g g' hgg
    refine LinearEquiv.ext fun v => ?_
    rw [hρ, hρ]
    congr 1
    apply Subtype.ext
    rw [hτU, hτU, hgg]
  refine ⟨linearEquivToGL.comp ρ, ?_, ?_, ?_⟩
  · have : Finite τ.range := hτ
    let c : τ.range → Γ := fun y => Classical.choose y.2
    have hc : ∀ y : τ.range, τ (c y) = y := fun y => Classical.choose_spec y.2
    refine Finite.of_surjective (fun y : τ.range =>
      (⟨linearEquivToGL (ρ (c y)), c y, rfl⟩ : (linearEquivToGL.comp ρ).range)) ?_
    rintro ⟨_, g, rfl⟩
    refine ⟨⟨τ g, g, rfl⟩, Subtype.ext ?_⟩
    show linearEquivToGL (ρ (c ⟨τ g, g, rfl⟩)) = linearEquivToGL (ρ g)
    rw [hdet _ _ (hc _)]
  · intro S hS
    have hlin : ∀ g, toLin' ((linearEquivToGL.comp ρ) g : Matrix (Fin D) (Fin D) k) =
        (ρ g : (Fin D → k) →ₗ[k] (Fin D → k)) := fun g => Matrix.toLin'_toMatrix' _
    let S' : Submodule k V := (S.comap (eU : U →ₗ[k] (Fin D → k))).map U.subtype
    have hS'U : S' ≤ U := by
      rintro _ ⟨u, -, rfl⟩
      exact u.2
    have hS'i : ∀ g, ∀ x ∈ S', τ g x ∈ S' := by
      rintro g _ ⟨u, hu, rfl⟩
      refine ⟨τU g u, ?_, rfl⟩
      show eU (τU g u) ∈ S
      have h1 := hS g (Submodule.mem_map_of_mem (f := toLin' ((linearEquivToGL.comp ρ) g :
        Matrix (Fin D) (Fin D) k)) hu)
      rw [hlin] at h1
      simp only [LinearEquiv.coe_coe] at h1
      rw [hρ, LinearEquiv.symm_apply_apply] at h1
      exact h1
    rcases hirr S' hS'U hS'i with h0 | hfull
    · left
      rw [eq_bot_iff]
      intro s hs
      have hmem : ((eU.symm s : U) : V) ∈ S' := ⟨eU.symm s, by
        show eU (eU.symm s) ∈ S
        rw [LinearEquiv.apply_symm_apply]
        exact hs, rfl⟩
      rw [h0, Submodule.mem_bot, ZeroMemClass.coe_eq_zero] at hmem
      rw [Submodule.mem_bot, ← LinearEquiv.apply_symm_apply eU s, hmem, map_zero]
    · right
      rw [eq_top_iff]
      intro s _
      have hmem : ((eU.symm s : U) : V) ∈ S' := by
        rw [hfull]
        exact (eU.symm s).2
      obtain ⟨u, hu, hu'⟩ := hmem
      have hu'' : u = eU.symm s := Subtype.ext hu'
      have h1 : eU u ∈ S := hu
      rw [hu'', LinearEquiv.apply_symm_apply] at h1
      exact h1
  · intro γ hγ x hx
    have h1 : ρ γ = 1 := by
      have h2 : LinearMap.toMatrix' (ρ γ : (Fin D → k) →ₗ[k] (Fin D → k)) =
          LinearMap.toMatrix' (LinearMap.id : (Fin D → k) →ₗ[k] (Fin D → k)) := by
        rw [LinearMap.toMatrix'_id]
        exact congrArg Units.val hγ
      exact LinearEquiv.ext fun v => LinearMap.congr_fun (LinearMap.toMatrix'.injective h2) v
    have h3 : τU γ ⟨x, hx⟩ = ⟨x, hx⟩ := by
      have h4 := congrArg (fun e : (Fin D → k) ≃ₗ[k] (Fin D → k) => e (eU ⟨x, hx⟩)) h1
      simp only [hρ, LinearEquiv.symm_apply_apply] at h4
      exact eU.injective h4
    exact congrArg Subtype.val h3

theorem mem_of_regular_trivial (N : Subgroup Γ) (γ : Γ)
    (h : ∀ v, inducedRepresentation N (1 : N →* GL (Fin 1) k) γ v = v) : γ ∈ N := by
  classical
  let v : (Γ ⧸ N) → Fin 1 → k := fun q _ => if q = QuotientGroup.mk 1 then 1 else 0
  have h1 := congrFun (congrFun (h v) (QuotientGroup.mk γ)) 0
  rw [inducedRepresentation_apply, inducedMap_apply, MonoidHom.one_apply, Units.val_one,
    one_mulVec, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel] at h1
  have h2 : (QuotientGroup.mk γ : Γ ⧸ N) = QuotientGroup.mk 1 := by
    by_contra hne
    simp [v, hne] at h1
  rw [QuotientGroup.eq, mul_one] at h2
  exact inv_mem_iff.1 h2

theorem finite_range_regular (N : Subgroup Γ) [Finite (Γ ⧸ N)] :
    Finite (inducedRepresentation N (1 : N →* GL (Fin 1) k)).range := by
  classical
  set τ := inducedRepresentation N (1 : N →* GL (Fin 1) k)
  have hdet : ∀ g g' : Γ, (∀ q : Γ ⧸ N, g⁻¹ • q = g'⁻¹ • q) → τ g = τ g' := by
    intro g g' hgg
    refine LinearEquiv.ext fun v => funext fun q => ?_
    rw [inducedRepresentation_apply, inducedRepresentation_apply, inducedMap_apply,
      inducedMap_apply, MonoidHom.one_apply, MonoidHom.one_apply, hgg]
  let c : τ.range → Γ := fun y => Classical.choose y.2
  have hc : ∀ y : τ.range, τ (c y) = y := fun y => Classical.choose_spec y.2
  refine Finite.of_injective (fun y : τ.range => fun q : Γ ⧸ N => (c y)⁻¹ • q) ?_
  intro y y' hyy
  apply Subtype.ext
  rw [← hc y, ← hc y']
  exact hdet _ _ (congrFun hyy)

end B0163
