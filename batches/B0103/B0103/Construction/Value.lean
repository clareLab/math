module

public import B0103.Construction.LiftData

@[expose] public section

namespace B0103

open Polynomial Finset

variable {n p : ℕ} {e r : Fin n → ℕ} {D : LiftData n}

namespace LiftData

theorem step_congr {α α' : Fin n → ℕ} {ℓ : ℕ} (h : ∀ k ∈ D.coordsAtDigit r ℓ, α' k = α k) :
    D.step p r α' ℓ = D.step p r α ℓ := by
  unfold step
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [h k hk]

theorem monomialValue_eq_tailMap (hp : p.Prime) {α : Fin n → ℕ}
    (hα : ∀ k, r k = 0 → α k = 0) {ℓ : ℕ} (hℓ : ℓ < D.digitBound) :
    D.monomialValue p r α = tailMap hp (D.suffixSteps p r α ℓ) ℓ (D.startExponent ℓ) (D.liftCount ℓ)
      (D.prefixValue p r α ℓ) (∏ i ∈ D.coordsAtDigit r ℓ, remainderMonomial p ℓ (r i) (α i)) := by
  rw [monomialValue, ite_eq_left hα, steps_split α hℓ, applySteps_append_cons]
  rfl

theorem prefixSteps_congr {α α' : Fin n → ℕ} {ℓ : ℕ}
    (h : ∀ k, D.digit k < ℓ → α' k = α k) :
    D.prefixSteps p r α' ℓ = D.prefixSteps p r α ℓ :=
  List.map_congr_left fun a ha => step_congr fun k hk => h k (by
    rw [(D.mem_coordsAtDigit.1 hk).2]; have := List.mem_range'_1.1 ha; omega)

theorem suffixSteps_congr {α α' : Fin n → ℕ} {ℓ : ℕ}
    (h : ∀ k, ℓ < D.digit k → α' k = α k) :
    D.suffixSteps p r α' ℓ = D.suffixSteps p r α ℓ :=
  List.map_congr_left fun a ha => step_congr fun k hk => h k (by
    rw [(D.mem_coordsAtDigit.1 hk).2]; have := List.mem_range'_1.1 ha; omega)

theorem prefixValue_congr {α α' : Fin n → ℕ} {ℓ : ℕ}
    (h : ∀ k, D.digit k < ℓ → α' k = α k) :
    D.prefixValue p r α' ℓ = D.prefixValue p r α ℓ := by
  rw [prefixValue, prefixValue, prefixSteps_congr h]

theorem dvd_sum_monomialValue (hp : p.Prime) (hD : D.Admissible p e r) {α : Fin n → ℕ}
    (hα : ∀ k, r k = 0 → α k = 0) {i : Fin n} (hi : 0 < r i) :
    (p : ℤ) ^ D.startExponent D.digitBound ∣ ∑ j ∈ range (p ^ e i),
      (((p ^ e i).choose (j + 1) : ℕ) : ℤ) * D.monomialValue p r (α + Pi.single i (j + 1)) := by
  have hℓ : D.digit i < D.digitBound := hD.digit_lt_digitBound i hi
  have hiℓ : i ∈ D.coordsAtDigit r (D.digit i) := D.mem_coordsAtDigit.2 ⟨hi, rfl⟩
  have hne : ∀ j : ℕ, ∀ k, k ≠ i → (α + Pi.single i (j + 1) : Fin n → ℕ) k = α k := by
    intro j k hk
    simp [Pi.single_eq_of_ne hk]
  have hterm : ∀ j : ℕ, D.monomialValue p r (α + Pi.single i (j + 1)) =
      tailMap hp (D.suffixSteps p r α (D.digit i)) (D.digit i) (D.startExponent (D.digit i))
        (D.liftCount (D.digit i)) (D.prefixValue p r α (D.digit i))
        (remainderMonomial p (D.digit i) (r i) (α i + (j + 1)) *
          ∏ k ∈ (D.coordsAtDigit r (D.digit i)).erase i,
            remainderMonomial p (D.digit i) (r k) (α k)) := by
    intro j
    have hα' : ∀ k, r k = 0 → (α + Pi.single i (j + 1) : Fin n → ℕ) k = 0 := by
      intro k hk
      have hki : k ≠ i := fun h => by rw [h] at hk; omega
      rw [hne j k hki, hα k hk]
    have hread : ∏ k ∈ D.coordsAtDigit r (D.digit i),
        remainderMonomial p (D.digit i) (r k) ((α + Pi.single i (j + 1) : Fin n → ℕ) k) =
        remainderMonomial p (D.digit i) (r i) (α i + (j + 1)) *
          ∏ k ∈ (D.coordsAtDigit r (D.digit i)).erase i,
            remainderMonomial p (D.digit i) (r k) (α k) := by
      rw [← Finset.mul_prod_erase _ _ hiℓ]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun k hk => by rw [hne j k (Finset.ne_of_mem_erase hk)]
    rw [monomialValue_eq_tailMap hp hα' hℓ, hread,
      suffixSteps_congr (ℓ := D.digit i) fun k hk => hne j k fun h => by rw [h] at hk; omega,
      prefixValue_congr (ℓ := D.digit i) fun k hk => hne j k fun h => by rw [h] at hk; omega]
  have hsum : ∑ j ∈ range (p ^ e i),
      (((p ^ e i).choose (j + 1) : ℕ) : ℤ) * D.monomialValue p r (α + Pi.single i (j + 1)) =
      tailMap hp (D.suffixSteps p r α (D.digit i)) (D.digit i) (D.startExponent (D.digit i))
        (D.liftCount (D.digit i)) (D.prefixValue p r α (D.digit i))
        (remainderMap p (D.digit i) (r i) (X ^ α i * ((X + 1) ^ p ^ e i - 1)) *
          ∏ k ∈ (D.coordsAtDigit r (D.digit i)).erase i,
            remainderMonomial p (D.digit i) (r k) (α k)) := by
    rw [← X_mul_binomialQuotient, binomialQuotient, Finset.mul_sum, Finset.mul_sum, map_sum,
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hC : ∀ x : ℤ[X], (((p ^ e i).choose (j + 1) : ℕ) : ℤ) *
        tailMap hp (D.suffixSteps p r α (D.digit i)) (D.digit i) (D.startExponent (D.digit i))
          (D.liftCount (D.digit i)) (D.prefixValue p r α (D.digit i)) x =
        tailMap hp (D.suffixSteps p r α (D.digit i)) (D.digit i) (D.startExponent (D.digit i))
          (D.liftCount (D.digit i)) (D.prefixValue p r α (D.digit i))
          ((p ^ e i).choose (j + 1) • x) := fun x => by rw [map_nsmul, nsmul_eq_mul]
    rw [hterm j, hC]
    congr 1
    rw [show (X : ℤ[X]) ^ α i * (X * ((((p ^ e i).choose (j + 1) : ℕ) : ℤ[X]) * X ^ j)) =
        (p ^ e i).choose (j + 1) • X ^ (α i + (j + 1)) by rw [nsmul_eq_mul]; ring,
      map_nsmul, remainderMap_X_pow, smul_mul_assoc]
  rw [hsum]
  have hdvd := dvd_tailMap hp (D.prefixValue p r α (D.digit i))
    (l := D.suffixSteps p r α (D.digit i)) (h := D.liftCount (D.digit i))
    (by
      rw [← hD.startExponent_succ]
      exact stepsCompatible_steps hD α _ _ _ (by omega))
    ((cyclotomicProduct_dvd_remainderMap hp (hD.digit_lt i hi) (hD.digit_add_startExponent_le i hi)
      (X ^ α i)).mul_right
        (∏ k ∈ (D.coordsAtDigit r (D.digit i)).erase i,
          remainderMonomial p (D.digit i) (r k) (α k)))
  have hfin : finalExponent (D.suffixSteps p r α (D.digit i)) (D.startExponent (D.digit i + 1)) =
      D.startExponent D.digitBound := by
    rw [suffixSteps, finalExponent_steps hD α,
      show D.digit i + 1 + (D.digitBound - D.digit i - 1) = D.digitBound by omega]
  rwa [← hD.startExponent_succ, hfin] at hdvd

theorem monomialValue_eq_zero_of_lt (hp : p.Prime) (hD : D.Admissible p e r) {α : Fin n → ℕ}
    {i : Fin n} (hi : 0 < r i) (hlt : α i < r i) : D.monomialValue p r α = 0 := by
  by_cases hα : ∀ k, r k = 0 → α k = 0
  · rw [monomialValue_eq_tailMap hp hα (hD.digit_lt_digitBound i hi),
      Finset.prod_eq_zero (D.mem_coordsAtDigit.2 ⟨hi, rfl⟩)
        (by rw [remainderMonomial, ite_eq_left hlt]),
      map_zero]
  · rw [monomialValue, ite_eq_right hα]

theorem prod_fiberwise_coordsAtDigit {M : Type*} [CommMonoid M] (hD : D.Admissible p e r)
    (f : Fin n → M) :
    ∏ ℓ ∈ range D.digitBound, ∏ i ∈ D.coordsAtDigit r ℓ, f i = ∏ i ∈ coordSupport r, f i :=
  Finset.prod_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2
    (hD.digit_lt_digitBound i (mem_coordSupport.1 hi))) f

theorem sum_fiberwise_coordsAtDigit {M : Type*} [AddCommMonoid M] (hD : D.Admissible p e r)
    (f : Fin n → M) :
    ∑ ℓ ∈ range D.digitBound, ∑ i ∈ D.coordsAtDigit r ℓ, f i = ∑ i ∈ coordSupport r, f i :=
  Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2
    (hD.digit_lt_digitBound i (mem_coordSupport.1 hi))) f

theorem eq_iff_of_support_subset {α : Fin n → ℕ} (hα : ∀ k, r k = 0 → α k = 0) :
    α = r ↔ ∀ i ∈ coordSupport r, α i = r i := by
  constructor
  · rintro rfl i _
    rfl
  · intro h
    funext i
    by_cases hi : 0 < r i
    · exact h i (mem_coordSupport.2 hi)
    · have : r i = 0 := by omega
      rw [this, hα i this]

theorem monomialValue_zmod (hp : p.Prime) (hD : D.Admissible p e r) (α : Fin n → ℕ) :
    ((D.monomialValue p r α : ℤ) : ZMod p) =
      (-1) ^ D.totalLift * if α = r then 1 else 0 := by
  by_cases hα : ∀ k, r k = 0 → α k = 0
  · have hprod : ((D.steps p r α).map fun b => eval 0 b.remainder).prod =
        if α = r then 1 else 0 := by
      rw [steps, List.map_map, prod_map_range']
      simp only [Function.comp_apply, step_remainder, zero_add, eval_prod]
      have hinner : ∀ ℓ ∈ range D.digitBound,
          ∏ i ∈ D.coordsAtDigit r ℓ, eval 0 (remainderMonomial p ℓ (r i) (α i)) =
            ∏ i ∈ D.coordsAtDigit r ℓ, (if α i = r i then (1 : ℤ) else 0) := by
        intro ℓ _
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨hri, hli⟩ := D.mem_coordsAtDigit.1 hi
        subst hli
        exact eval_zero_remainderMonomial _ _ (hD.digit_lt i hri) _
      rw [Finset.prod_congr rfl hinner,
        prod_fiberwise_coordsAtDigit hD (fun i => if α i = r i then (1 : ℤ) else 0),
        Finset.prod_boole]
      by_cases hr : α = r
      · rw [ite_eq_left hr, ite_eq_left ((eq_iff_of_support_subset hα).1 hr)]
      · rw [ite_eq_right hr, ite_eq_right fun h => hr ((eq_iff_of_support_subset hα).2 h)]
    rw [monomialValue, ite_eq_left hα, eval_zero_applySteps_zmod hp _ 0 1 (fun b hb => by
        obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hb
        exact le_trans hD.one_le_startExponent (startExponent_mono hD (Nat.zero_le ℓ))),
      hprod, totalLiftCount_steps, eval_one]
    push_cast
    ring
  · have hne : α ≠ r := by
      intro h
      apply hα
      intro k hk
      rw [h, hk]
    rw [monomialValue, ite_eq_right hα, ite_eq_right hne]
    simp

theorem monomialValue_comp_perm (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, r (σ i) = r i ∧ D.digit (σ i) = D.digit i) (α : Fin n → ℕ) :
    D.monomialValue p r (α ∘ σ) = D.monomialValue p r α := by
  have hmem : ∀ ℓ i, i ∈ D.coordsAtDigit r ℓ ↔ σ i ∈ D.coordsAtDigit r ℓ := by
    intro ℓ i
    rw [D.mem_coordsAtDigit, D.mem_coordsAtDigit, (hσ i).1, (hσ i).2]
  have hsteps : D.steps p r (α ∘ σ) = D.steps p r α := by
    refine List.map_congr_left fun ℓ _ => ?_
    unfold step
    congr 1
    exact Finset.prod_equiv σ (hmem ℓ) fun i _ => by
      rw [Function.comp_apply, (hσ i).1]
  have hshort : (∀ i, r i = 0 → (α ∘ σ) i = 0) ↔ ∀ i, r i = 0 → α i = 0 := by
    constructor
    · intro h j hj
      have := h (σ.symm j) (by rw [← (hσ (σ.symm j)).1, Equiv.apply_symm_apply, hj])
      rwa [Function.comp_apply, Equiv.apply_symm_apply] at this
    · intro h i hi
      exact h (σ i) (by rw [(hσ i).1, hi])
  unfold monomialValue
  rw [hsteps]
  exact if_congr hshort rfl rfl

end LiftData

end B0103
