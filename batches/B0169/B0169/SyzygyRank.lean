module

public import B0169.SymmetricLift

@[expose] public section

namespace B0169

open Module LinearMap

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_range_add_le_add {N : Type*} [AddCommGroup N] [Module K N] [Module.Finite K N]
    (f g : W →ₗ[K] N) :
    finrank K (range (f + g)) ≤ finrank K (range f) + finrank K (range g) :=
  (Submodule.finrank_mono (range_add_le f g)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem finrank_range_smulRight_le {N : Type*} [AddCommGroup N] [Module K N] (f : Dual K W)
    (x : N) : finrank K (range (f.smulRight x)) ≤ 1 := by
  have e : f.smulRight x = (LinearMap.toSpanSingleton K N x) ∘ₗ f := by
    ext u
    simp
  rw [e, range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    ((Submodule.finrank_le (range f)).trans (Module.finrank_self K).le)

theorem finrank_range_flip (γ : W →ₗ[K] W →ₗ[K] K) :
    finrank K (range γ.flip) = finrank K (range γ) := by
  have e : γ.flip = γ.dualMap ∘ₗ (Dual.eval K W) := by
    ext z u
    rfl
  have hs : range (Dual.eval K W) = ⊤ :=
    LinearMap.range_eq_top.2 (Module.evalEquiv K W).surjective
  rw [e, LinearMap.range_comp_of_range_eq_top _ hs]
  exact finrank_range_dualMap_eq_finrank_range γ

omit [FiniteDimensional K W] in
theorem exists_lt_finrank_range {B : Submodule K (W →ₗ[K] W →ₗ[K] K)} {L : ℕ}
    (hB : HasSlopeGT B L) {b : ℕ} (β : Fin b → (W →ₗ[K] W →ₗ[K] K)) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent K β) (ℓ : Fin b → Dual K W)
    (h0 : finrank K (range (LinearMap.pi ℓ)) ≠ 0) :
    ∃ w, L * finrank K (range (LinearMap.pi ℓ)) < finrank K (range (∑ i, ℓ i w • β i)) := by
  by_contra hn
  push Not at hn
  rcases finrank_range_pi_eq_zero_or_lt hB β hβB hβ ℓ _ hn with h | h <;> omega

theorem finrank_range_le_of_sub_mem {N : Type*} [AddCommGroup N] [Module K N]
    [Module.Finite K N] (f g : W →ₗ[K] N) (U : Submodule K N) (h : ∀ z, f z - g z ∈ U) :
    finrank K (range f) ≤ finrank K (range g) + finrank K U := by
  have hsub : range f ≤ range g ⊔ U := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.mem_sup.2 ⟨g z, mem_range_self _ _, f z - g z, h z, by abel⟩
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem eq_zero_of_forall_exists_mem {B : Submodule K (W →ₗ[K] W →ₗ[K] K)}
    (hB : HasSlopeGT B 3) {b : ℕ} (β : Fin b → (W →ₗ[K] W →ₗ[K] K)) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent K β) (μ ν : Fin b → Dual K W)
    (h : ∀ z, ∃ γ ∈ B, ∀ u w, γ u w = ∑ l, β l u z * μ l w + ∑ l, ν l u * β l w z) :
    μ = 0 ∧ ν = 0 := by
  let E : W →ₗ[K] W →ₗ[K] W →ₗ[K] K :=
    { toFun := fun z => ∑ l, (((β l).flip z).smulRight (μ l) + (ν l).smulRight ((β l).flip z))
      map_add' := fun z z' => by
        ext u w
        simp only [map_add, LinearMap.sum_apply, LinearMap.add_apply, smulRight_apply,
          LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      map_smul' := fun c z => by
        ext u w
        simp only [map_smul, LinearMap.sum_apply, LinearMap.add_apply, smulRight_apply,
          smul_eq_mul, LinearMap.flip_apply, LinearMap.smul_apply, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring }
  have hE : ∀ z u w, E z u w = ∑ l, β l u z * μ l w + ∑ l, ν l u * β l w z := by
    intro z u w
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.add_apply,
      smulRight_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply,
      Finset.sum_add_distrib]
  have hDB : range E ≤ B := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨γ, hγ, hγe⟩ := h z
    have e : E z = γ := by
      ext u w
      rw [hE, hγe]
    rw [e]
    exact hγ
  have hrank : ∀ z, finrank K (range (E z)) ≤
      finrank K (range (LinearMap.pi μ)) + finrank K (range (LinearMap.pi ν)) := fun z =>
    finrank_range_le_of_apply_eq (E z) μ ν (fun u l => β l u z) (fun w l => β l w z)
      fun u w => by
        rw [hE]
        congr 1
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hlow₁ : finrank K (range (LinearMap.pi μ)) ≠ 0 → 3 * finrank K (range (LinearMap.pi μ)) <
      finrank K (range E) + finrank K (range (LinearMap.pi ν)) := by
    intro ht
    obtain ⟨w, hw⟩ := exists_lt_finrank_range hB β hβB hβ μ ht
    let ev : (W →ₗ[K] W →ₗ[K] K) →ₗ[K] Dual K W :=
      { toFun := fun φ => φ.flip w
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have hF : finrank K (range (ev ∘ₗ E)) ≤ finrank K (range E) := by
      rw [range_comp]
      exact Submodule.finrank_map_le _ _
    have h1 := finrank_range_le_of_sub_mem (∑ i, μ i w • β i).flip (ev ∘ₗ E)
      (range (LinearMap.pi ν).dualMap) fun z => by
        have e : (∑ i, μ i w • β i).flip z - (ev ∘ₗ E) z = ∑ l, (-β l w z) • ν l := by
          ext u
          simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply, ev,
            LinearMap.coe_mk, AddHom.coe_mk, hE, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
          simp only [mul_comm (μ _ w), mul_comm (ν _ u)]
          ring
        rw [e]
        exact sum_smul_mem_range_dualMap_pi ν _
    rw [finrank_range_flip, finrank_range_dualMap_eq_finrank_range] at h1
    have h2 := h1.trans (Nat.add_le_add_right hF _)
    omega
  have hlow₂ : finrank K (range (LinearMap.pi ν)) ≠ 0 → 3 * finrank K (range (LinearMap.pi ν)) <
      finrank K (range E) + finrank K (range (LinearMap.pi μ)) := by
    intro ht
    obtain ⟨u, hu⟩ := exists_lt_finrank_range hB β hβB hβ ν ht
    let ev : (W →ₗ[K] W →ₗ[K] K) →ₗ[K] Dual K W :=
      { toFun := fun φ => φ u
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hF : finrank K (range (ev ∘ₗ E)) ≤ finrank K (range E) := by
      rw [range_comp]
      exact Submodule.finrank_map_le _ _
    have h1 := finrank_range_le_of_sub_mem (∑ i, ν i u • β i).flip (ev ∘ₗ E)
      (range (LinearMap.pi μ).dualMap) fun z => by
        have e : (∑ i, ν i u • β i).flip z - (ev ∘ₗ E) z = ∑ l, (-β l u z) • μ l := by
          ext w
          simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply, ev,
            LinearMap.coe_mk, AddHom.coe_mk, hE, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
          simp only [mul_comm (ν _ u)]
          ring
        rw [e]
        exact sum_smul_mem_range_dualMap_pi μ _
    rw [finrank_range_flip, finrank_range_dualMap_eq_finrank_range] at h1
    have h2 := h1.trans (Nat.add_le_add_right hF _)
    omega
  have hup : finrank K (range E) = 0 ∨ 3 * finrank K (range E) <
      finrank K (range (LinearMap.pi μ)) + finrank K (range (LinearMap.pi ν)) := by
    by_cases hD0 : range E = ⊥
    · left
      rw [hD0, finrank_bot]
    · right
      obtain ⟨φ, ⟨z, rfl⟩, hφ⟩ := hB (range E) hDB hD0
      exact lt_of_lt_of_le hφ (hrank z)
  have ht : finrank K (range (LinearMap.pi μ)) = 0 ∧ finrank K (range (LinearMap.pi ν)) = 0 := by
    by_cases h₁ : finrank K (range (LinearMap.pi μ)) = 0 <;>
      by_cases h₂ : finrank K (range (LinearMap.pi ν)) = 0
    · exact ⟨h₁, h₂⟩
    · have := hlow₂ h₂
      omega
    · have := hlow₁ h₁
      omega
    · have := hlow₁ h₁
      have := hlow₂ h₂
      omega
  exact ⟨eq_zero_of_finrank_range_pi_eq_zero ht.1, eq_zero_of_finrank_range_pi_eq_zero ht.2⟩

theorem eq_sum_of_mul_eq {B : Submodule K (W →ₗ[K] W →ₗ[K] K)} (hB : HasSlopeGT B 6) {b : ℕ}
    (β : Fin b → (W →ₗ[K] W →ₗ[K] K)) (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent K β)
    (c : W →ₗ[K] W →ₗ[K] K) (ℓ : Dual K W) (z₀ : W) (hz₀ : ℓ z₀ = 1)
    (m : Fin 3 → Fin b → Dual K W)
    (h : ∀ y₀ y₁ y₂, c y₀ y₁ * ℓ y₂ = ∑ i, β i y₁ y₂ * m 0 i y₀ + ∑ i, β i y₀ y₂ * m 1 i y₁ +
      ∑ i, β i y₀ y₁ * m 2 i y₂) :
    c = ∑ i, m 2 i z₀ • β i := by
  have ha : ∀ x, finrank K (range (∑ i, m 0 i x • β i)) ≤
      finrank K (range (LinearMap.pi (m 2))) + finrank K (range (LinearMap.pi (m 1))) + 1 := by
    intro x
    have e : ∑ i, m 0 i x • β i = (∑ i, m 0 i x • β i - (c x).smulRight ℓ) +
      (c x).smulRight ℓ := by abel
    rw [e]
    refine (finrank_range_add_le_add _ _).trans (Nat.add_le_add ?_
      (finrank_range_smulRight_le _ _))
    refine finrank_range_le_of_apply_eq _ (m 2) (m 1) (fun u i => -β i x u)
      (fun v i => -β i x v) fun u v => ?_
    have e₁ := h x u v
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      smulRight_apply, neg_mul, Finset.sum_neg_distrib]
    simp only [mul_comm (m 0 _ x)]
    linear_combination -e₁
  have hb : ∀ w, finrank K (range (∑ i, m 1 i w • β i)) ≤
      finrank K (range (LinearMap.pi (m 2))) + finrank K (range (LinearMap.pi (m 0))) + 1 := by
    intro w
    have e : ∑ i, m 1 i w • β i = (∑ i, m 1 i w • β i - (c.flip w).smulRight ℓ) +
      (c.flip w).smulRight ℓ := by abel
    rw [e]
    refine (finrank_range_add_le_add _ _).trans (Nat.add_le_add ?_
      (finrank_range_smulRight_le _ _))
    refine finrank_range_le_of_apply_eq _ (m 2) (m 0) (fun u i => -β i u w)
      (fun v i => -β i w v) fun u v => ?_
    have e₁ := h u w v
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      smulRight_apply, neg_mul, Finset.sum_neg_distrib, LinearMap.flip_apply]
    simp only [mul_comm (m 1 _ w)]
    linear_combination -e₁
  let m₂ : Fin b → Dual K W := fun i => m 2 i - m 2 i z₀ • ℓ
  have hm₂ : ∀ i z, m₂ i z = m 2 i (z - ℓ z • z₀) := by
    intro i z
    simp only [m₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul]
    ring
  have hc : ∀ z, finrank K (range (∑ i, m₂ i z • β i)) ≤
      finrank K (range (LinearMap.pi (m 1))) + finrank K (range (LinearMap.pi (m 0))) := by
    intro z
    have hz' : ℓ (z - ℓ z • z₀) = 0 := by simp [hz₀]
    refine finrank_range_le_of_apply_eq _ (m 1) (m 0) (fun u i => -β i u (z - ℓ z • z₀))
      (fun v i => -β i v (z - ℓ z • z₀)) fun u v => ?_
    have e₁ := h u v (z - ℓ z • z₀)
    rw [hz', mul_zero] at e₁
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, hm₂]
    simp only [mul_comm (m 2 _ (z - ℓ z • z₀))]
    linear_combination -e₁
  have hd : finrank K (range (LinearMap.pi (m 2))) ≤ finrank K (range (LinearMap.pi m₂)) + 1 := by
    have e : LinearMap.pi (m 2) = LinearMap.pi m₂ + ℓ.smulRight (fun i => m 2 i z₀) := by
      ext v i
      simp only [LinearMap.pi_apply, LinearMap.add_apply, Pi.add_apply, smulRight_apply,
        Pi.smul_apply, smul_eq_mul, m₂, LinearMap.sub_apply, LinearMap.smul_apply]
      ring
    rw [e]
    exact (finrank_range_add_le_add _ _).trans (Nat.add_le_add_left
      (finrank_range_smulRight_le _ _) _)
  rcases finrank_range_pi_eq_zero_or_lt hB β hβB hβ (m 0) _ ha with ha' | ha' <;>
  rcases finrank_range_pi_eq_zero_or_lt hB β hβB hβ (m 1) _ hb with hb' | hb' <;>
  rcases finrank_range_pi_eq_zero_or_lt hB β hβB hβ m₂ _ hc with hc' | hc'
  all_goals
    have h0 : m 0 = 0 := eq_zero_of_finrank_range_pi_eq_zero (by omega)
    have h1 : m 1 = 0 := eq_zero_of_finrank_range_pi_eq_zero (by omega)
    ext y₀ y₁
    have e₁ := h y₀ y₁ z₀
    simp only [h0, h1, Pi.zero_apply, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, hz₀, mul_one] at e₁
    simp only [e₁, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end B0169
