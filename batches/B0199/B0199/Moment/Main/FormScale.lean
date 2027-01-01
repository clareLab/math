module

public import B0199.Moment.Main.LowColumns
public import B0199.Moment.Main.CoboundaryDivision
public import B0198.RamifiedCharacters.Algebra.NormalizedForm
public import B0198.RamifiedCharacters.Algebra.LatticeComparison
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter Polynomial

variable (D : Datum)

set_option linter.deprecated false in
theorem cyclotomic_shift_eq : ∃ h : ℤ[X],
    (cyclotomic D.p ℤ).comp (X + 1) = X ^ (D.p - 1) + C (D.p : ℤ) * h := by
  obtain ⟨f, hf⟩ : ∃ f, f = (cyclotomic D.p ℤ).comp (X + 1) := ⟨_, rfl⟩
  have heis := cyclotomic_comp_X_add_one_isEisensteinAt D.p
  rw [← hf] at heis
  have hmon : f.Monic := by
    rw [hf, show (X + 1 : ℤ[X]) = X + C 1 by simp]
    refine (cyclotomic.monic D.p ℤ).comp (monic_X_add_C 1) fun h => ?_
    rw [natDegree_X_add_C] at h
    exact zero_ne_one h.symm
  have hdeg : f.natDegree = D.p - 1 := by
    rw [hf, natDegree_comp, show (X + 1 : ℤ[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one,
      natDegree_cyclotomic, Nat.totient_prime D.prime.out]
  have hdvd : C (D.p : ℤ) ∣ f - X ^ (D.p - 1) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_X_pow]
    rcases lt_trichotomy i (D.p - 1) with hi | rfl | hi
    · have hm := heis.mem (n := i) (by rw [hdeg]; exact hi)
      rw [if_neg hi.ne, sub_zero]
      rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hm
      exact hm
    · rw [if_pos rfl, ← hdeg, hmon.coeff_natDegree, sub_self]
      exact dvd_zero _
    · rw [if_neg hi.ne', sub_zero, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hi)]
      exact dvd_zero _
  obtain ⟨h, hh⟩ := hdvd
  refine ⟨h, ?_⟩
  rw [← hf, ← hh]
  ring

theorem aeval_cyclotomic_Z : aeval D.Z (cyclotomic D.p ℤ) = 0 := by
  have h := D.cyclotomic
  rw [← map_cyclotomic_int, ← algebraMap_int_eq, aeval_map_algebraMap] at h
  exact h

theorem lam_pow_pred_eq : ∃ h : ℤ[X],
    lam D ^ (D.p - 1) = (D.p : ℚ_[D.p]) • aeval (lam D) (-h) := by
  obtain ⟨h, hh⟩ := cyclotomic_shift_eq D
  refine ⟨h, ?_⟩
  have hZ : aeval (lam D) (X + 1 : ℤ[X]) = D.Z := by
    simp [lam]
  have e := congrArg (aeval (lam D)) hh
  rw [aeval_comp, hZ, aeval_cyclotomic_Z, map_add, map_pow, aeval_X, map_mul, aeval_C,
    map_natCast] at e
  rw [map_neg, smul_neg, eq_neg_iff_add_eq_zero, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  exact e.symm

theorem lat_aeval_lam (h : ℤ[X]) (T : Set (SpaceP D.p D.n)) :
    ∀ y ∈ Lat D T, aeval (lam D) h y ∈ Lat D T := by
  intro y hy
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, eq_intCast, ← zsmul_eq_mul, LinearMap.smul_apply]
    exact zsmul_mem (lat_lam_pow D T n y hy) a

theorem reductionP_coe (k : ℕ) (x : ℤ_[D.p]) :
    reductionP D.p k (x : ℚ_[D.p]) = PadicInt.toZModPow k x := by
  unfold reductionP
  have h : ‖(x : ℚ_[D.p])‖ ≤ 1 := x.norm_le_one
  rw [dite_eq_left h]
  rfl

variable {D}

theorem stable_twist {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    {v : Place D.F} (ψ : decomposition D.L v →* Multiplicative (ZMod D.p))
    (g : decomposition D.L v) : ∀ x ∈ T, localTwistP D.p D.L D.ρ D.Z v ψ g x ∈ T := by
  intro x hx
  change (D.Z ^ _ * D.ρ g.1) x ∈ T
  rw [mul_apply_eq_comp]
  exact stable_Z_pow hT.2.2 _ _ (hT.2.1 g.1 x hx)

theorem stable_lam_pow {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (a : ℕ) : ∀ x ∈ T, (lam D ^ a) x ∈ T := fun x hx =>
  lat_subset hT (lat_lam_pow D T a x (mem_lat_of_mem D T hx))

theorem isotropy_of_scaled {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (t : ℚ_[D.p]) (ht : t ≠ 0) (a : ℕ)
    (hint : ∀ x ∈ T, ∀ y ∈ T, ‖D.β ((t • lam D ^ a) x) y‖ ≤ 1) :
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* Multiplicative (ZMod D.p))
      (u w : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (D.p ^ k), IsLocallyConstant b ∧
        ∀ g h, reductionP D.p k (D.β ((t • lam D ^ a) (u.1 g))
          (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomicP D.p D.L g.val) * b h - b (g * h) := by
  intro v hv ψ u w hu hw hCu hCw k hk
  obtain ⟨T₀, ⟨⟨M₀, hM₀⟩, -⟩, c₀, hc₀, -, cup₀⟩ := D.iso
  obtain ⟨M, hM⟩ := hT.1
  have p0 : (D.p : ℚ_[D.p]) ≠ 0 := by exact_mod_cast D.prime.out.ne_zero
  have np : ‖(D.p : ℚ_[D.p])‖ = (D.p : ℝ)⁻¹ := Padic.norm_p
  have pinv : (D.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast D.prime.out.one_lt)
  have pinv0 : (0 : ℝ) ≤ (D.p : ℝ)⁻¹ := by positivity
  obtain ⟨a0, ha0⟩ := B0198.RamifiedCharacters.lattice_comparison D.p D.n M₀ M
  have cpos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have tpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos tpos cpos) pinv
  set e := a0 + j with he
  have hT₀ (x : SpaceP D.p D.n) (hx : x ∈ T) : (D.p : ℚ_[D.p]) ^ e • x ∈ T₀ := by
    have h0 := ha0 x (by rw [← hM]; exact hx)
    rw [hM₀, he, pow_add, mul_comm, mul_smul]
    exact B0198.RamifiedCharacters.lattice_smul_mem M₀
      (B0198.RamifiedCharacters.norm_prime_pow_le_one j) h0
  let U := lamPowCocycle a u
  have hU (d : decomposition D.L v) : U.1 d ∈ T := stable_lam_pow hT a _ (hu d)
  have hCU : Submodule.Quotient.mk U ∈ D.C v ψ :=
    D.stable (lamEquiv D a).toLinearEquiv
      (fun g x => by simp only [ContinuousLinearEquiv.coe_toLinearEquiv, lamEquiv_apply,
        lamPow_rho])
      (fun x => by simp only [ContinuousLinearEquiv.coe_toLinearEquiv, lamEquiv_apply,
        lamPow_Z])
      v ψ u U (fun d => (lamEquiv_apply D a _).symm) hCu
  let Λ : ℚ_[D.p] := c₀ * ((D.p : ℚ_[D.p]) ^ e * (D.p : ℚ_[D.p]) ^ e) / t
  have Λ0 : Λ ≠ 0 := div_ne_zero (mul_ne_zero hc₀ (mul_ne_zero (pow_ne_zero _ p0)
    (pow_ne_zero _ p0))) ht
  have Λ1 : ‖Λ‖ ≤ 1 := by
    show ‖c₀ * ((D.p : ℚ_[D.p]) ^ e * (D.p : ℚ_[D.p]) ^ e) / t‖ ≤ 1
    rw [norm_div, norm_mul, norm_mul, norm_pow, np, div_le_one tpos]
    have h1 : ((D.p : ℝ)⁻¹) ^ e ≤ ((D.p : ℝ)⁻¹) ^ j :=
      pow_le_pow_of_le_one pinv0 pinv.le (by omega)
    have h2 : ((D.p : ℝ)⁻¹) ^ e ≤ 1 := pow_le_one₀ pinv0 pinv.le
    have h3 : ((D.p : ℝ)⁻¹) ^ j * ‖c₀‖ < ‖t‖ := (lt_div_iff₀ cpos).mp hj
    have h4 : 0 ≤ ((D.p : ℝ)⁻¹) ^ e := pow_nonneg pinv0 e
    calc ‖c₀‖ * (((D.p : ℝ)⁻¹) ^ e * ((D.p : ℝ)⁻¹) ^ e)
        ≤ ‖c₀‖ * (((D.p : ℝ)⁻¹) ^ j * 1) := by gcongr
      _ ≤ ‖t‖ := by linarith
  let L₀ : ℤ_[D.p] := ⟨Λ, Λ1⟩
  have L0 : L₀ ≠ 0 := fun h => Λ0 (congrArg Subtype.val h)
  have hL := PadicInt.unitCoeff_spec L0
  set μ := PadicInt.unitCoeff L0 with hμ
  set m := L₀.valuation with hm
  have hσ := stable_twist hT ψ
  have hy (g h : decomposition D.L v) :
      ‖D.β ((t • lam D ^ a) (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))‖ ≤ 1 :=
    hint _ (hu g) _ (hσ g _ (hw h))
  let Y : decomposition D.L v → decomposition D.L v → ℤ_[D.p] := fun g h =>
    ⟨D.β ((t • lam D ^ a) (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h)), hy g h⟩
  have ident (g h : decomposition D.L v) :
      c₀ * D.β ((((D.p : ℚ_[D.p]) ^ e) • U).1 g)
        (localTwistP D.p D.L D.ρ D.Z v ψ g ((((D.p : ℚ_[D.p]) ^ e) • w).1 h)) =
      (((D.p : ℤ_[D.p]) ^ m * ((μ : ℤ_[D.p]) * Y g h) : ℤ_[D.p]) : ℚ_[D.p]) := by
    have e1 : ((D.p : ℤ_[D.p]) ^ m * ((μ : ℤ_[D.p]) * Y g h) : ℤ_[D.p]) = L₀ * Y g h := by
      rw [hL]
      ring
    rw [e1, PadicInt.coe_mul]
    change c₀ * D.β ((D.p : ℚ_[D.p]) ^ e • (lam D ^ a) (u.1 g))
      (localTwistP D.p D.L D.ρ D.Z v ψ g ((D.p : ℚ_[D.p]) ^ e • w.1 h)) =
      Λ * D.β ((t • lam D ^ a) (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have hΛt : Λ * t = c₀ * ((D.p : ℚ_[D.p]) ^ e * (D.p : ℚ_[D.p]) ^ e) :=
      div_mul_cancel₀ _ ht
    linear_combination (-(D.β ((lam D ^ a) (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))))
      * hΛt
  obtain ⟨b, hb, hbe⟩ := cup₀ v hv ψ (((D.p : ℚ_[D.p]) ^ e) • U) (((D.p : ℚ_[D.p]) ^ e) • w)
    (fun d => hT₀ _ (hU d)) (fun d => hT₀ _ (hw d))
    (by rw [Submodule.Quotient.mk_smul]; exact (D.C v ψ).smul_mem _ hCU)
    (by rw [Submodule.Quotient.mk_smul]; exact (D.C v ψ).smul_mem _ hCw)
    (m + k) (by omega)
  obtain ⟨c0, hc0l, hc0⟩ := coboundary_division_prime D.p D.F D.L (decomposition D.L v) m k
    (fun g h => (μ : ℤ_[D.p]) * Y g h) b hb (fun g h => by
      have hb' := hbe g h
      rw [ident, reductionP_coe] at hb'
      exact hb')
  refine ⟨fun g => PadicInt.toZModPow k ((μ⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * c0 g,
    hc0l.comp (fun z => PadicInt.toZModPow k ((μ⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * z), fun g h => ?_⟩
  have e2 : D.β ((t • lam D ^ a) (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h)) =
      ((Y g h : ℤ_[D.p]) : ℚ_[D.p]) := rfl
  have e3 : Y g h = ((μ⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * ((μ : ℤ_[D.p]) * Y g h) := by
    rw [Units.inv_mul_cancel_left]
  have hc := hc0 g h

  rw [e2, reductionP_coe, e3, map_mul, hc]
  show _ = PadicInt.toZModPow k ((μ⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * c0 g +
    PadicInt.toZModPow k (cyclotomicCharacter D.L D.p g.val.toRingEquiv : ℤ_[D.p]) *
      (PadicInt.toZModPow k ((μ⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * c0 h) -
    PadicInt.toZModPow k ((μ⁻¹ : ℤ_[D.p]ˣ) : ℤ_[D.p]) * c0 (g * h)
  ring

variable (D)

theorem formScale_exists {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    ∃ c : Module.End ℚ_[D.p] (SpaceP D.p D.n),
    c ∈ Algebra.adjoin ℚ_[D.p] {D.Z} ∧ Function.Bijective c ∧
    (∀ x ∈ T, ∀ y ∈ T, ‖D.β (c x) y‖ ≤ 1) ∧
    (∃ x y, lam D x ∈ T ∧ y ∈ T ∧ 1 < ‖D.β (c x) y‖) ∧
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* Multiplicative (ZMod D.p))
      (u w : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (D.p ^ k), IsLocallyConstant b ∧
        ∀ g h, reductionP D.p k (D.β (c (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomicP D.p D.L g.val) * b h - b (g * h) := by
  classical
  obtain ⟨M, hM⟩ := hT.1
  obtain ⟨s, hs, bound, x0, hx0, y0, hy0, hxy⟩ :=
    B0198.RamifiedCharacters.normalized_form D.p D.n M D.β D.ne
  rw [← hM] at bound hx0 hy0
  have p0 : (D.p : ℚ_[D.p]) ≠ 0 := by exact_mod_cast D.prime.out.ne_zero
  have np : ‖(D.p : ℚ_[D.p])‖ = (D.p : ℝ)⁻¹ := Padic.norm_p
  set t : ℚ_[D.p] := s / D.p with htdef
  have ht : t ≠ 0 := div_ne_zero hs p0
  obtain ⟨hpol, hhpol⟩ := lam_pow_pred_eq D
  let I : ℕ → Prop := fun a => ∀ x ∈ T, ∀ y ∈ T, ‖D.β ((t • lam D ^ a) x) y‖ ≤ 1
  have hIex : ∃ a, I a := by
    refine ⟨D.p - 1, fun x hx y hy => ?_⟩
    have hG : aeval (lam D) (-hpol) x ∈ T :=
      lat_subset hT (lat_aeval_lam D (-hpol) T x (mem_lat_of_mem D T hx))
    have e : (t • lam D ^ (D.p - 1)) x = s • aeval (lam D) (-hpol) x := by
      rw [hhpol, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, htdef,
        div_mul_cancel₀ s p0]
    rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact bound _ hG _ hy
  have hI0 : ¬ I 0 := by
    intro h
    have h1 := h x0 hx0 y0 hy0
    rw [pow_zero, LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearMap.smul_apply,
      smul_eq_mul, htdef, div_mul_eq_mul_div, hxy, norm_div, norm_one, np, one_div,
      inv_inv] at h1
    have : (1 : ℝ) < D.p := by exact_mod_cast D.prime.out.one_lt
    linarith
  set a := Nat.find hIex with ha
  have hIa : I a := Nat.find_spec hIex
  have ha0 : a ≠ 0 := fun h => hI0 (h ▸ hIa)
  have hIa1 : ¬ I (a - 1) := Nat.find_min hIex (by omega)
  refine ⟨t • lam D ^ a, ?_, ?_, hIa, ?_, isotropy_of_scaled hT t ht a hIa⟩
  · refine Subalgebra.smul_mem _ (Subalgebra.pow_mem _ ?_ a) t
    show D.Z - 1 ∈ _
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
      (Subalgebra.one_mem _)
  · constructor
    · intro x y hxy'
      rw [LinearMap.smul_apply, LinearMap.smul_apply] at hxy'
      exact lam_pow_injective D a (smul_right_injective _ ht hxy')
    · intro z
      refine ⟨(lamEquiv D a).symm (t⁻¹ • z), ?_⟩
      rw [LinearMap.smul_apply, ← lamEquiv_apply, ContinuousLinearEquiv.apply_symm_apply,
        smul_smul, mul_inv_cancel₀ ht, one_smul]
  · have hIa1' : ¬ ∀ x ∈ T, ∀ y ∈ T, ‖D.β ((t • lam D ^ (a - 1)) x) y‖ ≤ 1 := hIa1
    simp only [not_forall, not_le, exists_prop] at hIa1'
    obtain ⟨x', hx', y, hy, hlt⟩ := hIa1'
    have e1 : lam D ((lamEquiv D 1).symm x') = x' := by
      have e := (lamEquiv D 1).apply_symm_apply x'
      rwa [lamEquiv_apply, pow_one] at e
    refine ⟨(lamEquiv D 1).symm x', y, by rw [e1]; exact hx', hy, ?_⟩
    have e : (t • lam D ^ a) ((lamEquiv D 1).symm x') = (t • lam D ^ (a - 1)) x' := by
      rw [LinearMap.smul_apply, LinearMap.smul_apply]
      congr 1
      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hb, pow_succ, mul_apply_eq_comp, e1, Nat.add_sub_cancel]
    rw [e]
    exact hlt

theorem formScale_spec {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    let c := formScale D T
    c ∈ Algebra.adjoin ℚ_[D.p] {D.Z} ∧ Function.Bijective c ∧
    (∀ x ∈ T, ∀ y ∈ T, ‖D.β (c x) y‖ ≤ 1) ∧
    (∃ x y, lam D x ∈ T ∧ y ∈ T ∧ 1 < ‖D.β (c x) y‖) ∧
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* Multiplicative (ZMod D.p))
      (u w : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (D.p ^ k), IsLocallyConstant b ∧
        ∀ g h, reductionP D.p k (D.β (c (u.1 g)) (localTwistP D.p D.L D.ρ D.Z v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomicP D.p D.L g.val) * b h - b (g * h) := by
  have h := Classical.epsilon_spec (formScale_exists D hT)
  exact h

end B0199.Moment
