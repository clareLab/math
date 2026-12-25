module

public import B0120.Heisenberg.RankFormula
public import B0120.OrbitIntersection

@[expose] public section

namespace B0120

open Module Matrix

section Graphs

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem finrank_map_of_injective {X : Submodule K M} (f : M →ₗ[K] N)
    (hf : Function.Injective f) : finrank K ↥(X.map f) = finrank K X :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf X)).symm

theorem prod_id_injective (f : M →ₗ[K] N) :
    Function.Injective (LinearMap.id.prod f : M →ₗ[K] M × N) := fun x y h => by
  simpa using congrArg Prod.fst h

theorem map_ker_sub_eq (f g : M →ₗ[K] N) :
    (LinearMap.ker (f - g)).map (LinearMap.id.prod f) =
      LinearMap.range (LinearMap.id.prod f) ⊓ LinearMap.range (LinearMap.id.prod g) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v, rfl⟩, v, ?_⟩
    simp [hv]
  · rintro ⟨⟨v, rfl⟩, v', h⟩
    have h1 : v' = v := by simpa using congrArg Prod.fst h
    have h2 : g v' = f v := by simpa using congrArg Prod.snd h
    subst h1
    exact ⟨v', h2.symm, rfl⟩

theorem finrank_range_prod_inf (f g : M →ₗ[K] N) :
    finrank K ↥(LinearMap.range (LinearMap.id.prod f) ⊓ LinearMap.range (LinearMap.id.prod g)) =
      finrank K ↥(LinearMap.ker (f - g)) := by
  rw [← map_ker_sub_eq, finrank_map_of_injective _ (prod_id_injective f)]

theorem finrank_range_prod [FiniteDimensional K M] (f : M →ₗ[K] N) :
    finrank K ↥(LinearMap.range (LinearMap.id.prod f)) = finrank K M :=
  LinearMap.finrank_range_of_inj (prod_id_injective f)

theorem two_mul_finrank_le_of_split [FiniteDimensional K M] (D R R₁ R₂ : Submodule K M)
    (hD : D ≤ R) (h₁ : R₁ ≤ R) (h₂ : R₂ ≤ R) (hs : R ≤ R₁ ⊔ R₂) (hD₁ : D ⊓ R₁ = ⊥)
    (hD₂ : D ⊓ R₂ = ⊥) : 2 * finrank K D ≤ finrank K R := by
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq D R₁
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq D R₂
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
  rw [hD₁, finrank_bot] at e1
  rw [hD₂, finrank_bot] at e2
  have m1 := Submodule.finrank_mono (sup_le hD h₁)
  have m2 := Submodule.finrank_mono (sup_le hD h₂)
  have m3 := Submodule.finrank_mono hs
  omega

end Graphs

section Shear

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def shearEquiv (T : M →ₗ[K] M) : (M × M) ≃ₗ[K] M × M :=
  LinearEquiv.ofLinearMap
    ((LinearMap.fst K M M).prod (LinearMap.snd K M M + T ∘ₗ LinearMap.fst K M M))
    ((LinearMap.fst K M M).prod (LinearMap.snd K M M - T ∘ₗ LinearMap.fst K M M))
    (LinearMap.ext fun x => Prod.ext (by simp) (by simp))
    (LinearMap.ext fun x => Prod.ext (by simp) (by simp))

theorem shearEquiv_apply (T : M →ₗ[K] M) (x : M × M) :
    shearEquiv T x = (x.1, x.2 + T x.1) := rfl

end Shear

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}

def centralRepresentation (ψ : AddChar F K) (c : Fin b → F) :
    Representation K (Multiplicative F) ((Fin b → K) × (Fin b → K)) where
  toFun a := LinearMap.prodMap LinearMap.id (centralCharacter ψ c a.toAdd).mulVecLin
  map_one' := by
    refine LinearMap.ext fun x => Prod.ext (by simp) (funext fun i => ?_)
    simp [centralCharacter]
  map_mul' a a' := by
    refine LinearMap.ext fun x => Prod.ext (by simp) (funext fun i => ?_)
    simp [centralCharacter, Matrix.mulVec_diagonal, add_mul, AddChar.map_add_eq_mul, mul_assoc]

omit [Fintype F] [DecidableEq F] in
theorem centralRepresentation_apply (ψ : AddChar F K) (c : Fin b → F) (a : F)
    (x : (Fin b → K) × (Fin b → K)) :
    centralRepresentation ψ c (Multiplicative.ofAdd a) x = (x.1, centralCharacter ψ c a *ᵥ x.2) :=
  rfl

theorem mem_of_invariant (ψ : AddChar F K) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0)
    {c : Fin b → F} (hc : ∀ i, c i ≠ 0) {R : Submodule K ((Fin b → K) × (Fin b → K))}
    (hR : ∀ g, R.map (centralRepresentation ψ c g) ≤ R) {x : (Fin b → K) × (Fin b → K)}
    (hx : x ∈ R) : ((x.1, 0) : (Fin b → K) × (Fin b → K)) ∈ R := by
  set y := (Fintype.card F : K)⁻¹ • ∑ a : F, centralRepresentation ψ c (Multiplicative.ofAdd a) x
  have hmem : y ∈ R :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => hR _ (Submodule.mem_map_of_mem hx))
  have e1 : y.1 = x.1 := by
    simp only [y, Prod.smul_fst, Prod.fst_sum, centralRepresentation_apply, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have e2 : y.2 = 0 := by
    funext i
    have h := sum_addChar_mul ψ hψ (c i)
    rw [ite_eq_right (hc i)] at h
    simp only [y, Prod.smul_snd, Prod.snd_sum, centralRepresentation_apply, Pi.smul_apply,
      Finset.sum_apply, centralCharacter, Matrix.mulVec_diagonal, smul_eq_mul, Pi.zero_apply]
    rw [← Finset.sum_mul, h, zero_mul, mul_zero]
  have hy : y = (x.1, 0) := Prod.ext e1 e2
  rw [← hy]
  exact hmem

theorem two_mul_finrank_inf_le (ψ : AddChar F K) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0)
    {c : Fin b → F} (hc : ∀ i, c i ≠ 0) {R : Submodule K ((Fin b → K) × (Fin b → K))}
    (hR : ∀ g, R.map (centralRepresentation ψ c g) ≤ R) :
    2 * finrank K ↥(LinearMap.range (LinearMap.id.prod (-LinearMap.id)) ⊓ R) ≤ finrank K R := by
  set D := LinearMap.range
    (LinearMap.id.prod (-LinearMap.id) : (Fin b → K) →ₗ[K] (Fin b → K) × (Fin b → K))
  set R₁ := R ⊓ LinearMap.ker (LinearMap.snd K (Fin b → K) (Fin b → K))
  set R₂ := R ⊓ LinearMap.ker (LinearMap.fst K (Fin b → K) (Fin b → K))
  have hsplit : R ≤ R₁ ⊔ R₂ := by
    intro x hx
    have h1 := mem_of_invariant ψ hψ hq hc hR hx
    have h2 : ((0 : Fin b → K), x.2) ∈ R := by
      have := R.sub_mem hx h1
      convert this using 1
      ext <;> simp
    refine Submodule.mem_sup.2 ⟨(x.1, 0), ⟨h1, by simp⟩, (0, x.2), ⟨h2, by simp⟩, by simp⟩
  have hD₁ : D ⊓ R ⊓ R₁ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨⟨⟨v, rfl⟩, -⟩, -, hk⟩ := hx
    have hv : v = 0 := by simpa using hk
    simp [hv]
  have hD₂ : D ⊓ R ⊓ R₂ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨⟨⟨v, rfl⟩, -⟩, -, hk⟩ := hx
    have hv : v = 0 := by simpa using hk
    simp [hv]
  exact two_mul_finrank_le_of_split (D ⊓ R) R R₁ R₂ inf_le_right inf_le_left inf_le_left hsplit
    hD₁ hD₂

omit [Fintype F] [DecidableEq F] in
theorem map_shear_graph (ψ : AddChar F K) (c : Fin b → F) (B' : Matrix (Fin b) (Fin b) K)
    (l : F) :
    (LinearMap.range (LinearMap.id.prod (-(centralCharacter ψ c l + B').mulVecLin))).map
        (shearEquiv B'.mulVecLin : (Fin b → K) × (Fin b → K) →ₗ[K] (Fin b → K) × (Fin b → K)) =
      (LinearMap.range (LinearMap.id.prod (-LinearMap.id))).map
        (centralRepresentation ψ c (Multiplicative.ofAdd l)) := by
  rw [← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 1
  refine LinearMap.ext fun v => Prod.ext rfl ?_
  show -((centralCharacter ψ c l + B') *ᵥ v) + B' *ᵥ v = centralCharacter ψ c l *ᵥ (-v)
  rw [Matrix.add_mulVec, Matrix.mulVec_neg]
  abel

theorem two_mul_sum_finrank_inf_le (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) {c : Fin b → F} (hc : ∀ i, c i ≠ 0)
    (B' : Matrix (Fin b) (Fin b) K) (W : Submodule K ((Fin b → K) × (Fin b → K))) :
    2 * ∑ l, (finrank K ↥(LinearMap.range
      (LinearMap.id.prod (-(centralCharacter ψ c l + B').mulVecLin)) ⊓ W) : ℝ) ≤
      Fintype.card F * finrank K W := by
  set ρ := centralRepresentation ψ c
  set D := LinearMap.range
    (LinearMap.id.prod (-LinearMap.id) : (Fin b → K) →ₗ[K] (Fin b → K) × (Fin b → K))
  set S := shearEquiv (B'.mulVecLin : (Fin b → K) →ₗ[K] Fin b → K)
  have key := sum_finrank_inf_le ρ ⊥ D (W.map (S : (Fin b → K) × (Fin b → K) →ₗ[K] _))
    (fun g => by simp) bot_le bot_le (1 / 2) (fun R hR _ => by
      have h := two_mul_finrank_inf_le ψ hψ hq hc hR
      have h' : (2 : ℝ) * finrank K ↥(D ⊓ R) ≤ finrank K R := by exact_mod_cast h
      simp only [finrank_bot, Nat.cast_zero, sub_zero]
      linarith)
  have e : ∀ l, finrank K ↥(LinearMap.range
      (LinearMap.id.prod (-(centralCharacter ψ c l + B').mulVecLin)) ⊓ W) =
      finrank K ↥(D.map (ρ (Multiplicative.ofAdd l)) ⊓ W.map (S : _ →ₗ[K] _)) := by
    intro l
    rw [← map_shear_graph ψ c B' l, ← Submodule.map_inf _ S.injective,
      LinearEquiv.finrank_map_eq]
  simp only [finrank_bot, Nat.cast_zero, zero_add, sub_zero, LinearEquiv.finrank_map_eq,
    Fintype.card_multiplicative] at key
  have hsum : ∑ l, (finrank K ↥(LinearMap.range
      (LinearMap.id.prod (-(centralCharacter ψ c l + B').mulVecLin)) ⊓ W) : ℝ) =
      ∑ g, (finrank K ↥(D.map (ρ g) ⊓ W.map (S : _ →ₗ[K] _)) : ℝ) := by
    rw [← Equiv.sum_comp Multiplicative.ofAdd]
    exact Finset.sum_congr rfl fun l _ => by rw [e l]
  rw [hsum]
  linarith

end B0120
