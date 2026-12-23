module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace B0075

open Finset ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

noncomputable def characterSum (A : Finset V) (ψ : AddChar V ℂ) : ℂ :=
  ∑ a ∈ A, ψ a

omit [DecidableEq V] in
theorem characterSum_mul_conj (A : Finset V) (ψ : AddChar V ℂ) :
    characterSum A ψ * conj (characterSum A ψ) = ∑ a ∈ A, ∑ b ∈ A, ψ (a - b) := by
  simp only [characterSum, map_sum, sum_mul_sum, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, sub_eq_add_neg]

theorem sum_characterSum_mul_conj (A : Finset V) :
    ∑ ψ : AddChar V ℂ, characterSum A ψ * conj (characterSum A ψ) =
      (Fintype.card V * A.card : ℂ) := by
  simp only [characterSum_mul_conj]
  rw [sum_comm]
  have h : ∀ a ∈ A, ∑ ψ : AddChar V ℂ, ∑ b ∈ A, ψ (a - b) = Fintype.card V := fun a ha => by
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
    rw [sum_ite_eq A a]
    simp [ha]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_comm]

theorem sum_apply_neg_mul_characterSum_pow (A : Finset V) (x : V)
    (hx : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b - c - d ≠ x) :
    ∑ ψ : AddChar V ℂ, ψ (-x) * (characterSum A ψ * conj (characterSum A ψ)) ^ 2 = 0 := by
  have h : ∀ ψ : AddChar V ℂ, ψ (-x) * (characterSum A ψ * conj (characterSum A ψ)) ^ 2 =
      ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ A, ∑ d ∈ A, ψ (a + c - b - d - x) := by
    intro ψ
    rw [characterSum_mul_conj, pow_two]
    simp_rw [sum_mul_sum, mul_sum, ← AddChar.map_add_eq_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun d _ => ?_
    congr 1
    abel
  simp only [h]
  rw [sum_comm]
  refine sum_eq_zero fun a ha => ?_
  rw [sum_comm]
  refine sum_eq_zero fun c hc => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b hb => ?_
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  rw [AddChar.sum_apply_eq_ite, ite_eq_right (sub_ne_zero.2 (hx a ha c hc b hb d hd))]

theorem exists_subspace_subset_sumset {F : Type*} [Field F] [Fintype F] [Module F V]
    (A : Finset V) {L : ℕ} (hA : Fintype.card V ≤ L * A.card) :
    ∃ U : Submodule F V, Module.finrank F V ≤ Module.finrank F U + Fintype.card F * (2 * L ^ 2) ∧
      ∀ u ∈ U, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b - c - d = u := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : AddChar V ℂ → ℝ, T = fun ψ => ‖characterSum A ψ‖ ^ 2 := ⟨_, rfl⟩
  have hTnn : ∀ ψ, 0 ≤ T ψ := fun ψ => by rw [hT]; positivity
  have hTc : ∀ ψ, characterSum A ψ * conj (characterSum A ψ) = (T ψ : ℂ) := fun ψ => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hT]
  have hpars : ∑ ψ, T ψ = Fintype.card V * A.card := by
    have h := sum_characterSum_mul_conj A
    simp only [hTc] at h
    exact_mod_cast h
  have hVpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hA0 : 0 < A.card := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hA
    exact absurd hA (Nat.not_le.2 Fintype.card_pos)
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA0
  have hAV : (A.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ A
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (A.card : ℝ) ^ 3 / (2 * Fintype.card V) := ⟨_, rfl⟩
  obtain ⟨Spec, hSpec⟩ : ∃ Spec : Finset (AddChar V ℂ), Spec = univ.filter fun ψ => θ ≤ T ψ :=
    ⟨_, rfl⟩
  have hT0 : T 0 = (A.card : ℝ) ^ 2 := by simp [hT, characterSum]
  have h0Spec : (0 : AddChar V ℂ) ∈ Spec := by
    rw [hSpec, mem_filter, hT0, hθ, div_le_iff₀ (by positivity)]
    refine ⟨mem_univ _, ?_⟩
    nlinarith [pow_pos hApos 2]
  have hSpecCard : (Spec.card : ℝ) * θ ≤ Fintype.card V * A.card :=
    calc (Spec.card : ℝ) * θ = ∑ ψ ∈ Spec, θ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ψ ∈ Spec, T ψ := sum_le_sum fun ψ hψ => by
          rw [hSpec, mem_filter] at hψ
          exact hψ.2
      _ ≤ ∑ ψ, T ψ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ψ _ _ => hTnn ψ
      _ = _ := hpars
  have hSpecL : Spec.card ≤ 2 * L ^ 2 := by
    have hV : (Fintype.card V : ℝ) ≤ L * A.card := by exact_mod_cast hA
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)] at hSpecCard
    have h1 : ((Spec.card : ℝ) * (A.card : ℝ) ^ 2) * A.card ≤
        (2 * (Fintype.card V : ℝ) ^ 2) * A.card := by linarith
    have h2 := le_of_mul_le_mul_right h1 hApos
    have h3 : (Spec.card : ℝ) * (A.card : ℝ) ^ 2 ≤ (2 * (L : ℝ) ^ 2) * (A.card : ℝ) ^ 2 := by
      nlinarith [hV, hVpos.le]
    exact_mod_cast le_of_mul_le_mul_right h3 (by positivity)
  let U : Submodule F V :=
    { carrier := {x | ∀ ψ ∈ Spec, ∀ c : F, ψ (c • x) = 1}
      add_mem' := fun {x y} hx hy ψ hψ c => by
        rw [smul_add, AddChar.map_add_eq_mul, hx ψ hψ c, hy ψ hψ c, one_mul]
      zero_mem' := fun ψ _ c => by rw [smul_zero, AddChar.map_zero_eq_one]
      smul_mem' := fun d x hx ψ hψ c => by
        rw [smul_smul]
        exact hx ψ hψ (c * d) }
  have hmemU : ∀ x, x ∈ U ↔ ∀ ψ ∈ Spec, ∀ c : F, ψ (c • x) = 1 := fun x => Iff.rfl
  refine ⟨U, ?_, fun u hu => ?_⟩
  · let p := ringChar F
    have : CharP F p := ringChar.charP F
    have hp : p.Prime := CharP.char_is_prime F p
    have hpq : p ≤ Fintype.card F :=
      Nat.le_of_dvd Fintype.card_pos (ringChar.dvd (FiniteField.cast_card_eq_zero F))
    let R : Finset ℂ := (Polynomial.nthRoots p (1 : ℂ)).toFinset
    have hR : R.card ≤ p := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p 1)
    let Φ : V → Spec × F → ℂ := fun x i => i.1.1 (i.2 • x)
    have hΦ : ∀ x, Φ x ∈ Fintype.piFinset fun _ : Spec × F => R := fun x =>
      Fintype.mem_piFinset.2 fun i => by
        simp only [R, Φ, Multiset.mem_toFinset]
        rw [Polynomial.mem_nthRoots hp.pos, ← AddChar.map_nsmul_eq_pow,
          ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul, AddChar.map_zero_eq_one]
    have hfib : ∀ w ∈ univ.image Φ, #{x ∈ univ | Φ x = w} ≤ Fintype.card U := by
      intro w hw
      obtain ⟨x0, -, rfl⟩ := mem_image.1 hw
      calc #{x ∈ univ | Φ x = Φ x0} ≤ #((univ : Finset U).image fun u : U => (u : V) + x0) := by
            refine card_le_card fun x hx => ?_
            rw [mem_filter] at hx
            refine mem_image.2 ⟨⟨x - x0, (hmemU _).2 fun ψ hψ c => ?_⟩, mem_univ _, by simp⟩
            have h := congrFun hx.2 (⟨ψ, hψ⟩, c)
            simp only [Φ] at h
            have hne : ψ (c • x0) ≠ 0 := fun h0 => by
              simpa [h0] using AddChar.norm_apply ψ (c • x0)
            rw [smul_sub, AddChar.map_sub_eq_div, h, div_self hne]
        _ ≤ Fintype.card U := card_image_le.trans (by simp)
    have hcard : Fintype.card V ≤
        Fintype.card U * Fintype.card F ^ (Fintype.card F * Spec.card) :=
      calc Fintype.card V = #(univ : Finset V) := rfl
        _ ≤ Fintype.card U * #(univ.image Φ) := card_le_mul_card_image univ _ hfib
        _ ≤ Fintype.card U * #(Fintype.piFinset fun _ : Spec × F => R) :=
          Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.2 fun x _ => hΦ x))
        _ ≤ Fintype.card U * Fintype.card F ^ (Fintype.card F * Spec.card) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod,
            Fintype.card_coe, mul_comm Spec.card]
          exact (Nat.pow_le_pow_left hR _).trans (Nat.pow_le_pow_left hpq _)
    rw [Module.card_eq_pow_finrank (K := F) (V := V), Module.card_eq_pow_finrank (K := F) (V := U),
      ← pow_add] at hcard
    have h := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).1 hcard
    calc Module.finrank F V ≤ Module.finrank F U + Fintype.card F * Spec.card := h
      _ ≤ _ := by gcongr
  · by_contra hne
    push Not at hne
    have h1 := sum_apply_neg_mul_characterSum_pow A u hne
    simp only [hTc] at h1
    have h2 : ∑ ψ, (ψ (-u)).re * T ψ ^ 2 = 0 := by
      have h := congrArg Complex.re h1
      simpa [Complex.re_sum, Complex.mul_re, ← Complex.ofReal_pow] using h
    have hspec : ∀ ψ ∈ Spec, (ψ (-u)).re = 1 := fun ψ hψ => by
      have h := (hmemU u).1 hu ψ hψ (-1)
      rw [neg_one_smul] at h
      simp [h]
    have hre : ∀ ψ : AddChar V ℂ, -1 ≤ (ψ (-u)).re := fun ψ => by
      have h := Complex.abs_re_le_norm (ψ (-u))
      rw [AddChar.norm_apply] at h
      linarith [(abs_le.1 h).1]
    rw [← sum_filter_add_sum_filter_not univ (fun ψ => θ ≤ T ψ), ← hSpec] at h2
    have h3 : (A.card : ℝ) ^ 4 ≤ ∑ ψ ∈ Spec, (ψ (-u)).re * T ψ ^ 2 := by
      rw [sum_congr rfl fun ψ hψ => by rw [hspec ψ hψ, one_mul]]
      calc (A.card : ℝ) ^ 4 = T 0 ^ 2 := by rw [hT0]; ring
        _ ≤ ∑ ψ ∈ Spec, T ψ ^ 2 :=
          single_le_sum (f := fun ψ => T ψ ^ 2) (fun ψ _ => by positivity) h0Spec
    have h4 : -(θ * (Fintype.card V * A.card)) ≤
        ∑ ψ ∈ univ.filter (fun ψ => ¬θ ≤ T ψ), (ψ (-u)).re * T ψ ^ 2 := by
      have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
      calc -(θ * (Fintype.card V * A.card)) = -(θ * ∑ ψ, T ψ) := by rw [hpars]
        _ ≤ -(θ * ∑ ψ ∈ univ.filter (fun ψ => ¬θ ≤ T ψ), T ψ) := by
          have := sum_le_sum_of_subset_of_nonneg (filter_subset (fun ψ => ¬θ ≤ T ψ) univ)
            fun ψ _ _ => hTnn ψ
          nlinarith
        _ = ∑ ψ ∈ univ.filter (fun ψ => ¬θ ≤ T ψ), -(θ * T ψ) := by
          rw [mul_sum, sum_neg_distrib]
        _ ≤ _ := sum_le_sum fun ψ hψ => by
          have hlt : T ψ < θ := not_le.1 (mem_filter.1 hψ).2
          nlinarith [hre ψ, hTnn ψ]
    have h5 : θ * (Fintype.card V * A.card) = (A.card : ℝ) ^ 4 / 2 := by
      rw [hθ]
      field_simp
    have h6 : (0 : ℝ) < (A.card : ℝ) ^ 4 := by positivity
    linarith

omit [DecidableEq V] in
theorem card_ker_mul_card {F : Type*} [Field F] [Fintype F] [Module F V] (U : Submodule F V)
    (ℓ : V →ₗ[F] F) (h : ∃ u ∈ U, ℓ u ≠ 0) :
    Nat.card (LinearMap.ker (ℓ ∘ₗ U.subtype)) * Fintype.card F = Nat.card U := by
  classical
  obtain ⟨u, hu, hℓ⟩ := h
  have hrange : LinearMap.range (ℓ ∘ₗ U.subtype) = ⊤ := by
    refine eq_top_iff.2 fun c _ => ⟨(c / ℓ u) • ⟨u, hu⟩, ?_⟩
    simp [div_mul_cancel₀ c hℓ]
  have hrank := LinearMap.finrank_range_add_finrank_ker (ℓ ∘ₗ U.subtype)
  rw [hrange, finrank_top, Module.finrank_self] at hrank
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := U), Module.card_eq_pow_finrank (K := F)
    (V := LinearMap.ker (ℓ ∘ₗ U.subtype)), ← pow_succ, ← hrank, add_comm]

end B0075
