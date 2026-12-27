module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace B0163

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {G : Type*}

structure IsAveragingSet (τ : G → V ≃ₗ[k] V) (R : Finset G) : Prop where
  card_ne_zero : (R.card : k) ≠ 0
  perm : ∀ g, ∃ σ : R ≃ R, ∀ x : R, ∃ c : k, c ≠ 0 ∧ ∀ v, τ g (τ x v) = c • τ (σ x) v

theorem symm_mem_of_map_le [FiniteDimensional k V] (e : V ≃ₗ[k] V) {S : Submodule k V}
    (h : S.map (e : V →ₗ[k] V) ≤ S) {v : V} (hv : v ∈ S) : e.symm v ∈ S := by
  have heq : S.map (e : V →ₗ[k] V) = S :=
    Submodule.eq_of_le_of_finrank_eq h (LinearEquiv.finrank_map_eq e S)
  rw [← heq] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  simpa using hw

noncomputable def averageConjugate (τ : G → V ≃ₗ[k] V) (R : Finset G) (p : V →ₗ[k] V) :
    V →ₗ[k] V :=
  (R.card : k)⁻¹ • ∑ x : R, (τ x : V →ₗ[k] V) ∘ₗ p ∘ₗ ((τ x).symm : V →ₗ[k] V)

namespace IsAveragingSet

variable {τ : G → V ≃ₗ[k] V} {R : Finset G}

theorem conj_apply (hR : IsAveragingSet τ R) (g : G) (p : V →ₗ[k] V) :
    ∃ σ : R ≃ R, ∀ (x : R) (v : V),
      τ g (τ x (p ((τ x).symm v))) = τ (σ x) (p ((τ (σ x)).symm (τ g v))) := by
  obtain ⟨σ, hσ⟩ := hR.perm g
  refine ⟨σ, fun x v => ?_⟩
  obtain ⟨c, hc, h⟩ := hσ x
  have h1 : ∀ u, τ x u = (τ g).symm (c • τ (σ x) u) := fun u => by
    rw [← h, LinearEquiv.symm_apply_apply]
  have h2 : (τ x).symm v = c⁻¹ • (τ (σ x)).symm (τ g v) := by
    apply (τ x).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, h1, LinearEquiv.apply_symm_apply, map_smul,
      LinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h, h2, map_smul, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem averageConjugate_comm (hR : IsAveragingSet τ R) (g : G) (p : V →ₗ[k] V) (v : V) :
    averageConjugate τ R p (τ g v) = τ g (averageConjugate τ R p v) := by
  obtain ⟨σ, hσ⟩ := hR.conj_apply g p
  simp only [averageConjugate, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, map_sum, hσ]
  congr 1
  exact (Equiv.sum_comp σ fun x => τ x (p ((τ x).symm (τ g v)))).symm

theorem exists_invariant_compl [FiniteDimensional k V] (hR : IsAveragingSet τ R)
    {S S' : Submodule k V} (hS : ∀ g, S.map (τ g : V →ₗ[k] V) ≤ S)
    (hS' : ∀ g, S'.map (τ g : V →ₗ[k] V) ≤ S') (hle : S' ≤ S) :
    ∃ S'' : Submodule k V, (∀ g, S''.map (τ g : V →ₗ[k] V) ≤ S'') ∧ S' ⊓ S'' = ⊥ ∧
      S' ⊔ S'' = S := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S'
  set p : V →ₗ[k] V := S'.projection C hC with hp
  have hp1 : ∀ v, p v ∈ S' := fun v => Submodule.projection_apply_mem hC v
  have hp2 : ∀ s ∈ S', p s = s := fun s hs => Submodule.projection_apply_of_mem_left hC hs
  set a := averageConjugate τ R p with ha
  have hmemτ : ∀ (x : G) {s : V}, s ∈ S' → τ x s ∈ S' := fun x s hs =>
    hS' x (Submodule.mem_map_of_mem hs)
  have ha1 : ∀ v, a v ∈ S' := fun v => by
    simp only [ha, averageConjugate, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact S'.smul_mem _ (S'.sum_mem fun x _ => hmemτ x (hp1 _))
  have ha2 : ∀ s ∈ S', a s = s := fun s hs => by
    simp only [ha, averageConjugate, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have : ∀ x : R, τ x (p ((τ x).symm s)) = s := fun x => by
      rw [hp2 _ (symm_mem_of_map_le (τ x) (hS' x) hs), LinearEquiv.apply_symm_apply]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hR.card_ne_zero, one_smul]
  refine ⟨S ⊓ LinearMap.ker a, fun g => ?_, ?_, ?_⟩
  · rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    refine ⟨hS g (Submodule.mem_map_of_mem hv1), ?_⟩
    have hv2' : a v = 0 := hv2
    show a (τ g v) = 0
    rw [ha, hR.averageConjugate_comm, ← ha, hv2', map_zero]
  · rw [eq_bot_iff]
    intro v hv
    have h1 : a v = 0 := hv.2.2
    rw [ha2 v hv.1] at h1
    exact (Submodule.mem_bot k).2 h1
  · refine le_antisymm (sup_le hle inf_le_left) fun v hv => ?_
    have hav : a v ∈ S := hle (ha1 v)
    refine Submodule.mem_sup.2 ⟨a v, ha1 v, v - a v, ⟨S.sub_mem hv hav, ?_⟩, by abel⟩
    show a (v - a v) = 0
    rw [map_sub, ha2 _ (ha1 v), sub_self]

end IsAveragingSet

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

theorem IsAveragingSet.fst {τ₁ : G → V₁ ≃ₗ[k] V₁} {τ₂ : G → V₂ ≃ₗ[k] V₂} {R : Finset G}
    (hR : IsAveragingSet (fun g => (τ₁ g).prodCongr (τ₂ g)) R) : IsAveragingSet τ₁ R := by
  refine ⟨hR.card_ne_zero, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := hR.perm g
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨c, hc, h⟩ := hσ x
  exact ⟨c, hc, fun v => by simpa using congrArg Prod.fst (h (v, 0))⟩

theorem finrank_range_add_finrank_le [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    (M : V₁ →ₗ[k] V₂) (E₁ : Submodule k V₁) (F : Submodule k V₂) (hE : E₁.map M ≤ F) :
    finrank k ↥(LinearMap.range M) + finrank k E₁ ≤ finrank k V₁ + finrank k F := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl E₁
  have h1 : LinearMap.range M = E₁.map M ⊔ C.map M := by
    rw [LinearMap.range_eq_map, ← hC.sup_eq_top, Submodule.map_sup]
  have h2 := Submodule.finrank_add_eq_of_isCompl hC
  have h3 : finrank k ↥(LinearMap.range M) ≤ finrank k ↥(E₁.map M) + finrank k ↥(C.map M) := by
    rw [h1]
    exact Submodule.finrank_add_le_finrank_add_finrank _ _
  have h4 := Submodule.finrank_map_le M C
  have h5 : finrank k ↥(E₁.map M) ≤ finrank k F := Submodule.finrank_mono hE
  omega

theorem exists_equivariant_rank_le [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    (τ₁ : G → V₁ ≃ₗ[k] V₁) (τ₂ : G → V₂ ≃ₗ[k] V₂) {R : Finset G}
    (hR : IsAveragingSet (fun g => (τ₁ g).prodCongr (τ₂ g)) R) (Y : V₁ →ₗ[k] V₂)
    (Λ : Submodule k (V₁ × V₂))
    (hΛ : ∀ g, Λ.map ((τ₁ g).prodCongr (τ₂ g)).toLinearMap ≤ Λ) :
    ∃ X : V₁ →ₗ[k] V₂, (∀ g v, X (τ₁ g v) = τ₂ g (X v)) ∧
      finrank k ↥(LinearMap.range (X - Y)) + 2 * finrank k ↥(Λ ⊓ Y.graph) ≤
        finrank k Λ + finrank k V₁ := by
  set τ : G → (V₁ × V₂) ≃ₗ[k] (V₁ × V₂) := fun g => (τ₁ g).prodCongr (τ₂ g) with hτ
  set Kf := LinearMap.ker (LinearMap.fst k V₁ V₂) with hKf
  have hKf : ∀ g, Kf.map (τ g : _ →ₗ[k] _) ≤ Kf := by
    rintro g _ ⟨u, hu, rfl⟩
    have hu' : u.1 = 0 := hu
    show (τ g u).1 = 0
    simp [hτ, hu']
  have hK : ∀ g, (Λ ⊓ Kf).map (τ g : _ →ₗ[k] _) ≤ Λ ⊓ Kf := fun g =>
    (Submodule.map_inf_le _).trans (inf_le_inf (hΛ g) (hKf g))
  obtain ⟨Λ', hΛ'inv, hΛ'inf, hΛ'sup⟩ := hR.exists_invariant_compl hΛ hK inf_le_left
  have hinj : Function.Injective (LinearMap.fst k V₁ V₂ ∘ₗ Λ'.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    have hu1 : (u : V₁ × V₂).1 = 0 := hu
    have hmem : (u : V₁ × V₂) ∈ (Λ ⊓ Kf) ⊓ Λ' := ⟨⟨(le_sup_right.trans hΛ'sup.le) u.2, hu1⟩, u.2⟩
    rw [hΛ'inf, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot k).2 (Subtype.ext hmem)
  set D := LinearMap.range (LinearMap.fst k V₁ V₂ ∘ₗ Λ'.subtype) with hD
  set e := LinearEquiv.ofInjective _ hinj with he
  have hDinv : ∀ g, D.map (τ₁ g : V₁ →ₗ[k] V₁) ≤ D := by
    rintro g _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨⟨τ g u, hΛ'inv g (Submodule.mem_map_of_mem u.2)⟩, ?_⟩
    simp [hτ]
  obtain ⟨D', hD'inv, hDD'inf, hDD'sup⟩ :=
    hR.fst.exists_invariant_compl (S := ⊤) (S' := D) (fun _ => le_top) hDinv le_top
  have hc : IsCompl D D' := ⟨disjoint_iff.2 hDD'inf, codisjoint_iff.2 hDD'sup⟩
  set ψ : D →ₗ[k] V₂ := LinearMap.snd k V₁ V₂ ∘ₗ Λ'.subtype ∘ₗ (e.symm : D →ₗ[k] Λ') with hψ
  set π := Submodule.projectionOnto D D' hc with hπ
  have he1 : ∀ u : Λ', ((e u : D) : V₁) = (u : V₁ × V₂).1 := fun u => rfl
  have hψu : ∀ u : Λ', ψ (e u) = (u : V₁ × V₂).2 := fun u => by
    simp [hψ]
  have hproj : ∀ (d : V₁) (hd : d ∈ D) (d' : V₁), d' ∈ D' → π (d + d') = ⟨d, hd⟩ := by
    intro d hd d' hd'
    rw [hπ, map_add, Submodule.projectionOnto_apply_of_mem_left hc hd,
      Submodule.projectionOnto_apply_right hc ⟨d', hd'⟩, add_zero]
  refine ⟨ψ ∘ₗ π, fun g v => ?_, ?_⟩
  · have hv : v = (π v : V₁) + (v - π v) := by abel
    have hv' : v - (π v : V₁) ∈ D' := by
      have h := Submodule.projection_add_projection_eq_self hc v
      have h2 : v - (π v : V₁) = D'.projection D hc.symm v := (eq_sub_of_add_eq' h).symm
      rw [h2]
      exact Submodule.projection_apply_mem _ _
    obtain ⟨u, hu⟩ : ∃ u : Λ', e u = π v := ⟨e.symm (π v), e.apply_symm_apply _⟩
    have hτu : (τ g u : V₁ × V₂) ∈ Λ' := hΛ'inv g (Submodule.mem_map_of_mem u.2)
    have hd : τ₁ g (π v : V₁) ∈ D := hDinv g (Submodule.mem_map_of_mem (π v).2)
    have h1 : π (τ₁ g v) = ⟨τ₁ g (π v : V₁), hd⟩ := by
      conv_lhs => rw [hv, map_add]
      exact hproj _ hd _ (hD'inv g (Submodule.mem_map_of_mem hv'))
    have h2 : e ⟨τ g u, hτu⟩ = ⟨τ₁ g (π v : V₁), hd⟩ := by
      apply Subtype.ext
      rw [he1]
      simp only [hτ, LinearEquiv.prodCongr_apply]
      rw [← he1, hu]
    simp only [LinearMap.comp_apply]
    rw [h1, ← h2, hψu, ← hu, hψu]
    simp [hτ]
  · set E₁ := (Λ ⊓ Y.graph).map (LinearMap.fst k V₁ V₂) with hE₁
    have hE₁rank : finrank k E₁ = finrank k ↥(Λ ⊓ Y.graph) := by
      have hinjg : Function.Injective
          (LinearMap.fst k V₁ V₂ ∘ₗ (Λ ⊓ Y.graph).subtype) := by
        intro a b hab
        apply Subtype.ext
        have ha2 : (a : V₁ × V₂).2 = Y (a : V₁ × V₂).1 := (LinearMap.mem_graph_iff _ _).1 a.2.2
        have hb2 : (b : V₁ × V₂).2 = Y (b : V₁ × V₂).1 := (LinearMap.mem_graph_iff _ _).1 b.2.2
        have hab' : (a : V₁ × V₂).1 = (b : V₁ × V₂).1 := hab
        exact Prod.ext hab' (by rw [ha2, hb2, hab'])
      rw [hE₁, ← LinearMap.finrank_range_of_inj hinjg, LinearMap.range_comp,
        Submodule.range_subtype]
    have hmapsto : E₁.map (ψ ∘ₗ π - Y) ≤ (Λ ⊓ Kf).map (LinearMap.snd k V₁ V₂) := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw2 : w.2 = Y w.1 := (LinearMap.mem_graph_iff _ _).1 hw.2
      have hwΛ : w ∈ Λ := hw.1
      rw [← hΛ'sup] at hwΛ
      obtain ⟨k0, hk0, u0, hu0, hsum⟩ := Submodule.mem_sup.1 hwΛ
      have hk01 : k0.1 = 0 := hk0.2
      have hu01 : u0.1 = w.1 := by
        have := congrArg Prod.fst hsum
        simp only [Prod.fst_add, hk01, zero_add] at this
        exact this
      have hdD : w.1 ∈ D := ⟨⟨u0, hu0⟩, hu01⟩
      have hπw : π w.1 = ⟨w.1, hdD⟩ := by
        have := hproj w.1 hdD 0 (Submodule.zero_mem _)
        rwa [add_zero] at this
      have heu : e ⟨u0, hu0⟩ = ⟨w.1, hdD⟩ := Subtype.ext hu01
      refine ⟨-k0, (Λ ⊓ Kf).neg_mem hk0, ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, Prod.snd_neg]
      rw [hπw, ← heu, hψu]
      have := congrArg Prod.snd hsum
      simp only [Prod.snd_add] at this
      rw [← hw2, ← this]
      abel
    have h1 := finrank_range_add_finrank_le (ψ ∘ₗ π - Y) E₁ _ hmapsto
    have h2 := Submodule.finrank_map_le (LinearMap.snd k V₁ V₂) (Λ ⊓ Kf)
    have h3 : (Λ ⊓ Kf) ⊓ (Λ ⊓ Y.graph) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have hu1 : u.1 = 0 := hu.1.2
      have hu2 : u.2 = Y u.1 := (LinearMap.mem_graph_iff _ _).1 hu.2.2
      rw [hu1, map_zero] at hu2
      exact (Submodule.mem_bot k).2 (Prod.ext hu1 hu2)
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (Λ ⊓ Kf) (Λ ⊓ Y.graph)
    have h5 := Submodule.finrank_mono (sup_le (inf_le_left : Λ ⊓ Kf ≤ Λ)
      (inf_le_left : Λ ⊓ Y.graph ≤ Λ))
    rw [h3, finrank_bot] at h4
    omega

end B0163
