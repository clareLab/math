module

public import B0120.GaussCirculant.OrbitAverage
public import Mathlib.Algebra.Group.AddChar

@[expose] public section

namespace B0120

open Module

variable {F K V : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [AddCommGroup V]
  [Module K V]

omit [Fintype F] [DecidableEq F] in
theorem addChar_ne_zero (ψ : AddChar F K) (z : F) : ψ z ≠ 0 := fun h => by
  have e := AddChar.map_add_eq_mul ψ z (-z)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at e
  exact one_ne_zero e

def mulShiftChar (ψ : AddChar F K) (σ : F) : Multiplicative F →* Kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun a => ψ (a.toAdd * σ)
      map_one' := by simp
      map_mul' := fun a a' => by simp [add_mul, AddChar.map_add_eq_mul] }

omit [Fintype F] [DecidableEq F] in
theorem mulShiftChar_apply (ψ : AddChar F K) (σ a : F) :
    ((mulShiftChar ψ σ (Multiplicative.ofAdd a) : Kˣ) : K) = ψ (a * σ) := rfl

omit [Fintype F] in
theorem mulShiftChar_injective {ψ : AddChar F K} (hψ : ψ ≠ 1) :
    Function.Injective (mulShiftChar ψ) := by
  intro x y hxy
  by_contra hne
  obtain ⟨a₀, ha₀⟩ : ∃ a, ψ a ≠ 1 := by
    by_contra h
    exact hψ (DFunLike.ext _ _ fun a => by
      rw [one_apply]
      by_contra ha
      exact h ⟨a, ha⟩)
  have hd : x - y ≠ 0 := sub_ne_zero.2 hne
  have h1 := congrArg
    (fun χ : Multiplicative F →* Kˣ => ((χ (Multiplicative.ofAdd (a₀ * (x - y)⁻¹)) : Kˣ) : K))
    hxy
  simp only [mulShiftChar_apply] at h1
  have h2 : a₀ * (x - y)⁻¹ * x = a₀ * (x - y)⁻¹ * y + a₀ := by
    rw [← sub_eq_iff_eq_add', ← mul_sub, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  rw [h2, AddChar.map_add_eq_mul] at h1
  exact ha₀ (mul_left_cancel₀ (addChar_ne_zero ψ _) (h1.trans (mul_one _).symm))

def mulShiftUnitChar (ψ : AddChar F K) (x : Fˣ) : Multiplicative F →* Kˣ :=
  mulShiftChar ψ x

omit [Fintype F] [DecidableEq F] in
theorem mulShiftUnitChar_apply (ψ : AddChar F K) (x : Fˣ) (a : F) :
    ((mulShiftUnitChar ψ x (Multiplicative.ofAdd a) : Kˣ) : K) = ψ (a * x) := rfl

omit [Fintype F] in
theorem mulShiftUnitChar_injective {ψ : AddChar F K} (hψ : ψ ≠ 1) :
    Function.Injective (mulShiftUnitChar ψ) := by
  intro x y hxy
  by_contra hne
  obtain ⟨a₀, ha₀⟩ : ∃ a, ψ a ≠ 1 := by
    by_contra h
    exact hψ (DFunLike.ext _ _ fun a => by
      rw [one_apply]
      by_contra ha
      exact h ⟨a, ha⟩)
  have hd : (x : F) - y ≠ 0 := sub_ne_zero.2 fun h => hne (Units.ext h)
  have h1 := congrArg
    (fun χ : Multiplicative F →* Kˣ => ((χ (Multiplicative.ofAdd (a₀ * ((x : F) - y)⁻¹)) : Kˣ) : K))
    hxy
  simp only [mulShiftUnitChar_apply] at h1
  have h2 : a₀ * ((x : F) - y)⁻¹ * x = a₀ * ((x : F) - y)⁻¹ * y + a₀ := by
    rw [← sub_eq_iff_eq_add', ← mul_sub, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  rw [h2, AddChar.map_add_eq_mul] at h1
  exact ha₀ (mul_left_cancel₀ (addChar_ne_zero ψ _) (h1.trans (mul_one _).symm))

def twistMap (ψ : AddChar F K) (a : F) : (Fˣ → V) →ₗ[K] Fˣ → V :=
  characterRepresentation (mulShiftUnitChar ψ) (Multiplicative.ofAdd a)

omit [Fintype F] [DecidableEq F] in
theorem twistMap_apply (ψ : AddChar F K) (a : F) (v : Fˣ → V) (x : Fˣ) :
    twistMap ψ a v x = ψ (a * x) • v x := rfl

def scaling (c : Fˣ) : (Fˣ → V) ≃ₗ[K] Fˣ → V :=
  LinearEquiv.funCongrLeft K V (Equiv.mulLeft c)

omit [Fintype F] [DecidableEq F] in
theorem scaling_apply (c : Fˣ) (v : Fˣ → V) (x : Fˣ) : scaling (K := K) c v x = v (c * x) := rfl

omit [Fintype F] [DecidableEq F] in
theorem scaling_comp_twistMap (ψ : AddChar F K) (a : F) (c : Fˣ) :
    (scaling (K := K) (V := V) c : (Fˣ → V) →ₗ[K] Fˣ → V) ∘ₗ twistMap ψ a =
      twistMap ψ (a * c) ∘ₗ (scaling (K := K) (V := V) c : (Fˣ → V) →ₗ[K] Fˣ → V) := by
  refine LinearMap.ext fun v => funext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, scaling_apply,
    twistMap_apply, Units.val_mul, mul_assoc]

variable [FiniteDimensional K V]

theorem map_equiv_eq_of_le {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (e : M ≃ₗ[K] M) {Y : Submodule K M} (h : Y.map (e : M →ₗ[K] M) ≤ Y) :
    Y.map (e : M →ₗ[K] M) = Y :=
  Submodule.eq_of_le_of_finrank_le h (LinearEquiv.finrank_map_eq e Y).ge

omit [DecidableEq F] in
theorem finrank_twist_inf_eq (ψ : AddChar F K) {Y H : Submodule K (Fˣ → V)}
    (hYc : ∀ c : Fˣ, Y.map (scaling (K := K) (V := V) c : (Fˣ → V) →ₗ[K] Fˣ → V) ≤ Y)
    (hHc : ∀ c : Fˣ, H.map (scaling (K := K) (V := V) c : (Fˣ → V) →ₗ[K] Fˣ → V) ≤ H)
    {a b : F} (c : Fˣ)
    (h : a * c = b) :
    finrank K ↥(Y.map (twistMap ψ a) ⊓ H) = finrank K ↥(Y.map (twistMap ψ b) ⊓ H) := by
  subst h
  have e : (Y.map (twistMap ψ a) ⊓ H).map (scaling (K := K) (V := V) c : (Fˣ → V) →ₗ[K] Fˣ → V) =
      Y.map (twistMap ψ (a * c)) ⊓ H := by
    rw [Submodule.map_inf _ (scaling (K := K) (V := V) c).injective,
      map_equiv_eq_of_le (scaling (K := K) (V := V) c) (hHc c),
      ← Submodule.map_comp, scaling_comp_twistMap, Submodule.map_comp,
      map_equiv_eq_of_le (scaling (K := K) (V := V) c) (hYc c)]
  rw [← e, LinearEquiv.finrank_map_eq]

theorem finrank_twist_inf_le_chainPairing {ι τ : Type*} [Fintype ι] [Fintype τ] {ψ : AddChar F K}
    (hψ : ψ ≠ 1)
    (hι : Fintype.card ι = Fintype.card Fˣ) (W : ι → Submodule K V) (R : τ → Submodule K V)
    (Y H : Submodule K (Fˣ → V))
    (hYc : ∀ c : Fˣ, Y.map (scaling (K := K) (V := V) c : (Fˣ → V) →ₗ[K] Fˣ → V) ≤ Y)
    (hHc : ∀ c : Fˣ, H.map (scaling (K := K) (V := V) c : (Fˣ → V) →ₗ[K] Fˣ → V) ≤ H)
    (hY : ∀ U : Submodule K V, finrank K ↥(Y ⊓ Submodule.pi Set.univ (fun _ => U)) =
      ∑ i, finrank K ↥(W i ⊓ U))
    (hH : ∀ U : Submodule K V, finrank K ↥(H ⊓ Submodule.pi Set.univ (fun _ => U)) =
      ∑ t, finrank K ↥(R t ⊓ U))
    {P : ℕ → Submodule K V} {s : ℕ → ℝ}
    (hP : IsHarderNarasimhanFiltration (familyDegree W) P s) {b : F} (hb : b ≠ 0) :
    ((Fintype.card F : ℝ) - 1) * finrank K ↥(Y.map (twistMap ψ b) ⊓ H) ≤
      Fintype.card F * ∑ t, chainPairing P s (R t) := by
  classical
  have key := sum_finrank_orbit_le_pairing (G := Multiplicative F) (mulShiftUnitChar ψ)
    (mulShiftUnitChar_injective hψ) (Set.range fun c : Fˣ => Equiv.mulLeft c)
    (fun x y => ⟨Equiv.mulLeft (y * x⁻¹), ⟨_, rfl⟩, by simp⟩) hι W Y H
    (by rintro _ ⟨c, rfl⟩; exact hYc c) hY hP
  have hrhs : ∑ j ∈ Finset.range (finrank K V), s (j + 1) *
      ((finrank K ↥(H ⊓ Submodule.pi Set.univ (fun _ => P (j + 1))) : ℝ) -
        finrank K ↥(H ⊓ Submodule.pi Set.univ (fun _ => P j))) =
      ∑ t, chainPairing P s (R t) := by
    simp only [hH, chainPairing]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hrhs, Fintype.card_multiplicative] at key
  refine le_trans ?_ key
  rw [← Equiv.sum_comp Multiplicative.ofAdd]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  calc ((Fintype.card F : ℝ) - 1) * finrank K ↥(Y.map (twistMap ψ b) ⊓ H)
      = ∑ _a ∈ Finset.univ.erase (0 : F), (finrank K ↥(Y.map (twistMap ψ b) ⊓ H) : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
    _ = ∑ a ∈ Finset.univ.erase (0 : F), (finrank K ↥(Y.map (twistMap ψ a) ⊓ H) : ℝ) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        have hc : a * ((Units.mk0 (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha0) hb) : Fˣ) : F) = b := by
          rw [Units.val_mk0, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
        rw [finrank_twist_inf_eq ψ hYc hHc _ hc]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => Nat.cast_nonneg _

end B0120
