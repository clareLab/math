module

public import B0136.Extension
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0136

theorem sum_sign_dot : ∀ t : Space, ∑ l : Space, sign (dot l t) = if t = 0 then 8 else 0 := by
  decide

theorem exists_eigenfunctional {r : ℕ}
    (ρ : Representation ℤ ElementaryAbelianGroup (Fin (r + 1) → ℤ)) :
    ∃ (l : Space) (ψ : (Fin (r + 1) → ℤ) →ₗ[ℤ] ℤ), ψ ≠ 0 ∧
      ∀ g v, ψ (ρ g v) = (character l g : ℤ) * ψ v := by
  let φ₀ : (Fin (r + 1) → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 0
  let T : Space → ((Fin (r + 1) → ℤ) →ₗ[ℤ] ℤ) :=
    fun l => ∑ g, (character l g : ℤ) • (φ₀ ∘ₗ ρ g)
  have hTapply : ∀ l v, T l v = ∑ g, (character l g : ℤ) * φ₀ (ρ g v) := by
    intro l v
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
  have hT : ∀ l k v, T l (ρ k v) = (character l k : ℤ) * T l v := by
    intro l k v
    rw [hTapply, hTapply, Finset.mul_sum]
    have h1 : ∀ g, (character l g : ℤ) * φ₀ (ρ g (ρ k v)) =
        (character l k : ℤ) * ((character l (g * k) : ℤ) * φ₀ (ρ (g * k) v)) := by
      intro g
      rw [map_mul ρ, mul_apply_eq_comp, map_mul (character l), Units.val_mul]
      have := character_mul_self (character l) k
      linear_combination (-((character l g : ℤ) * φ₀ (ρ g (ρ k v)))) * this
    rw [Finset.sum_congr rfl fun g _ => h1 g]
    exact Equiv.sum_comp (Equiv.mulRight k)
      (fun g => (character l k : ℤ) * ((character l g : ℤ) * φ₀ (ρ g v)))
  have hsum : ∀ v, ∑ l, T l v = 8 * φ₀ v := by
    intro v
    simp only [hTapply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, character_coe, sum_sign_dot]
    rw [Finset.sum_eq_single 1]
    · simp [toSpace_one]
    · intro g _ hg
      rw [ite_eq_right (fun h => hg ((toSpace_eq_zero_iff g).1 h)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ 1) h
  by_cases h : ∃ l, T l ≠ 0
  · obtain ⟨l, hl⟩ := h
    exact ⟨l, T l, hl, hT l⟩
  · simp only [not_exists, not_not] at h
    have := hsum (Pi.single 0 1)
    simp [h, φ₀] at this

theorem exists_primitive_eigenfunctional {r : ℕ}
    (ρ : Representation ℤ ElementaryAbelianGroup (Fin (r + 1) → ℤ)) :
    ∃ (l : Space) (φ : (Fin (r + 1) → ℤ) →ₗ[ℤ] ℤ) (v₀ : Fin (r + 1) → ℤ), φ v₀ = 1 ∧
      ∀ g v, φ (ρ g v) = (character l g : ℤ) * φ v := by
  obtain ⟨l, ψ, hψ, hψρ⟩ := exists_eigenfunctional ρ
  set d := Submodule.IsPrincipal.generator (LinearMap.range ψ) with hd
  have hdI : d ∈ LinearMap.range ψ := Submodule.IsPrincipal.generator_mem _
  have hd0 : d ≠ 0 := by
    intro h0
    apply hψ
    rw [← LinearMap.range_eq_bot, Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, ← hd, h0]
  have hdvd : ∀ v, d ∣ ψ v := by
    intro v
    have hv : ψ v ∈ LinearMap.range ψ := LinearMap.mem_range_self ψ v
    rw [Submodule.IsPrincipal.mem_iff_eq_smul_generator] at hv
    obtain ⟨s, hs⟩ := hv
    exact ⟨s, by rw [hs, ← hd, smul_eq_mul, mul_comm]⟩
  have hcancel : ∀ v, d * (ψ v / d) = ψ v := fun v => Int.mul_ediv_cancel' (hdvd v)
  let φ : (Fin (r + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun v => ψ v / d
      map_add' := fun v w => by
        apply mul_left_cancel₀ hd0
        rw [mul_add, hcancel, hcancel, hcancel, map_add]
      map_smul' := fun c v => by
        apply mul_left_cancel₀ hd0
        rw [hcancel, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_left_comm,
          hcancel] }
  obtain ⟨v₀, hv₀⟩ := LinearMap.mem_range.1 hdI
  refine ⟨l, φ, v₀, ?_, fun g v => ?_⟩
  · change ψ v₀ / d = 1
    rw [hv₀, Int.ediv_self hd0]
  · change ψ (ρ g v) / d = (character l g : ℤ) * (ψ v / d)
    apply mul_left_cancel₀ hd0
    rw [hcancel, hψρ, mul_left_comm, hcancel]

theorem exists_block_decomposition {r : ℕ}
    (ρ : Representation ℤ ElementaryAbelianGroup (Fin (r + 1) → ℤ)) :
    ∃ (l : Space) (ρ' : Representation ℤ ElementaryAbelianGroup (Fin r → ℤ))
      (h : ElementaryAbelianGroup → (Fin r → ℤ)) (hh : IsCocycle ρ' (character l) h),
      RepresentationIso ρ (blockRepresentation ρ' (character l) h hh) := by
  obtain ⟨l, φ, v₀, hv₀, hφ⟩ := exists_primitive_eigenfunctional ρ
  set χ := character l
  set W := LinearMap.ker φ
  have hW : ∀ g, W ≤ W.comap (ρ g) := by
    intro g w hw
    rw [Submodule.mem_comap, LinearMap.mem_ker, hφ, LinearMap.mem_ker.1 hw, mul_zero]
  let ρW := ρ.subrepresentation W hW
  have hmemW : ∀ g, ρ g v₀ - (χ g : ℤ) • v₀ ∈ W := by
    intro g
    rw [LinearMap.mem_ker, map_sub, map_zsmul, hφ, hv₀, smul_eq_mul, sub_self]
  let hfun : ElementaryAbelianGroup → W := fun g => ⟨ρ g v₀ - (χ g : ℤ) • v₀, hmemW g⟩
  have hcoc : IsCocycle ρW χ hfun := by
    intro g k
    apply Subtype.ext
    simp only [hfun, ρW, Submodule.coe_add, Submodule.coe_smul,
      Representation.subrepresentation_apply, LinearMap.coe_restrict_apply, map_mul,
      mul_apply_eq_comp,
      Units.val_mul, map_sub, map_zsmul, smul_sub, smul_smul, mul_comm (χ k : ℤ)]
    abel
  have hmem2 : ∀ v, v - φ v • v₀ ∈ W := by
    intro v
    rw [LinearMap.mem_ker, map_sub, map_zsmul, hv₀, smul_eq_mul, mul_one, sub_self]
  let P : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] ℤ × W :=
    { toFun := fun v => (φ v, ⟨v - φ v • v₀, hmem2 v⟩)
      invFun := fun p => p.1 • v₀ + (p.2 : Fin (r + 1) → ℤ)
      map_add' := fun v w => by
        refine Prod.ext (map_add φ v w) (Subtype.ext ?_)
        change v + w - φ (v + w) • v₀ = (v - φ v • v₀) + (w - φ w • v₀)
        rw [map_add, add_smul]
        abel
      map_smul' := fun c v => by
        refine Prod.ext (map_smul φ c v) (Subtype.ext ?_)
        change c • v - φ (c • v) • v₀ = c • (v - φ v • v₀)
        rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
      left_inv := fun v => by
        change φ v • v₀ + (v - φ v • v₀) = v
        abel
      right_inv := fun p => by
        obtain ⟨c, w⟩ := p
        have hw : φ w = 0 := LinearMap.mem_ker.1 w.2
        have hφc : φ (c • v₀ + (w : Fin (r + 1) → ℤ)) = c := by
          rw [map_add, map_zsmul, hv₀, hw, smul_eq_mul, mul_one, add_zero]
        refine Prod.ext hφc (Subtype.ext ?_)
        change c • v₀ + (w : Fin (r + 1) → ℤ) - φ (c • v₀ + (w : Fin (r + 1) → ℤ)) • v₀ = w
        rw [hφc]
        abel }
  have hP : RepresentationIso ρ (blockRepresentation ρW χ hfun hcoc) := by
    refine ⟨P, fun g v => ?_⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change φ (ρ g v) = (χ g : ℤ) * φ v
      exact hφ g v
    · change ρ g v - φ (ρ g v) • v₀ =
        ρ g (v - φ v • v₀) + φ v • (ρ g v₀ - (χ g : ℤ) • v₀)
      rw [hφ, map_sub, map_zsmul, smul_sub, smul_smul, mul_comm]
      abel
  obtain ⟨k, bW⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (r + 1))) W
  have := Module.Free.of_basis bW
  have := Module.Finite.of_basis bW
  have hk : k = r := by
    have h1 := P.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_eq_card_basis bW,
      Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  let eW : W ≃ₗ[ℤ] (Fin r → ℤ) := (bW.reindex (finCongr hk)).equivFun
  have hQ : ∀ g w, eW (ρW g w) = transportRepresentation eW ρW g (eW w) := by
    intro g w
    rw [transportRepresentation_apply, LinearEquiv.symm_apply_apply]
  exact ⟨l, transportRepresentation eW ρW, fun g => eW (hfun g), hcoc.map eW hQ,
    hP.trans (blockRepresentation_iso_map eW hQ χ hfun hcoc)⟩

end B0136
