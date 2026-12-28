module

public import B0174.Gap.Relative
public import B0174.Gap.Generation
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0174

open Finset Statements

noncomputable section

section Group

variable {G : Type*} [Group G] {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
  (ρ : G →* (𝒦 →ₗᵢ[ℂ] 𝒦))

theorem rep_mul_apply (g h : G) (w : 𝒦) : ρ (g * h) w = ρ g (ρ h w) := by
  rw [map_mul, LinearIsometry.coe_mul, Function.comp_apply]

theorem rep_mul_inv_apply (g : G) (w : 𝒦) : ρ g (ρ g⁻¹ w) = w := by
  rw [← rep_mul_apply, mul_inv_cancel, map_one, LinearIsometry.coe_one, id_eq]

theorem norm_rep_mul_sub_le (g h : G) (v : 𝒦) :
    ‖ρ (g * h) v - v‖ ≤ ‖ρ g v - v‖ + ‖ρ h v - v‖ := by
  have e : ρ (g * h) v - v = ρ g (ρ h v - v) + (ρ g v - v) := by
    rw [rep_mul_apply, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometry.norm_map, add_comm]

theorem norm_rep_inv_sub (g : G) (v : 𝒦) : ‖ρ g⁻¹ v - v‖ = ‖ρ g v - v‖ := by
  rw [← LinearIsometry.norm_map (ρ g), map_sub, rep_mul_inv_apply, norm_sub_rev]

theorem exists_two_mul_norm_sq_le [Fintype G] (v : 𝒦)
    (hv : ∀ u : 𝒦, (∀ g, ρ g u = u) → inner ℂ u v = 0) :
    ∃ g, 2 * ‖v‖ ^ 2 ≤ ‖ρ g v - v‖ ^ 2 := by
  set w := ∑ g, ρ g v with hw
  have hinv : ∀ h, ρ h w = w := by
    intro h
    rw [hw, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by
      rw [Equiv.coe_mulLeft, rep_mul_apply]
  have h0 := hv w hinv
  rw [hw, sum_inner] at h0
  have hre : ∑ g, RCLike.re (inner ℂ (ρ g v) v) = 0 := by
    have := congrArg RCLike.re h0
    rwa [map_sum, map_zero] at this
  have : ∃ g, RCLike.re (inner ℂ (ρ g v) v) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := Finset.sum_pos (fun g _ => hc g) Finset.univ_nonempty
    linarith
  obtain ⟨g, hg⟩ := this
  refine ⟨g, ?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map]
  linarith

end Group

variable {p : ℕ} [Fact p.Prime]
  {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
  (ρ : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) →* (𝒦 →ₗᵢ[ℂ] 𝒦))

theorem norm_rep_elementarySL_two_le {i j : Fin 3} (hij : i ≠ j) (v : 𝒦) (ε : ℝ)
    (hε : ‖ρ (elementarySL i j 1) v - v‖ ≤ ε) (t : ZMod p) (ht : t = 2 ∨ t = -2) :
    ‖ρ (elementarySL i j t) v - v‖ ≤ 2 * ε := by
  have e2 : elementarySL i j (2 : ZMod p) = elementarySL i j 1 * elementarySL i j 1 := by
    rw [elementarySL_add hij]
    norm_num
  have h2 : ‖ρ (elementarySL i j (2 : ZMod p)) v - v‖ ≤ 2 * ε := by
    rw [e2]
    have := norm_rep_mul_sub_le ρ (elementarySL i j 1) (elementarySL i j 1) v
    linarith
  rcases ht with rfl | rfl
  · exact h2
  · have e : elementarySL i j (-2 : ZMod p) = (elementarySL i j 2)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (elementarySL_mul_neg hij 2)).symm
    rw [e, norm_rep_inv_sub]
    exact h2

theorem norm_rep_columnHom_le (i j c : Fin 3) (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (v : 𝒦) (ε : ℝ) (hε : ∀ k l : Fin 3, k ≠ l → ‖ρ (elementarySL k l 1) v - v‖ ≤ ε)
    (x : ZMod p × ZMod p) :
    ‖ρ (columnHom i j c hic hjc (Multiplicative.ofAdd x)) v - v‖ ≤
      2 * Real.sqrt (16 * ε * ‖v‖ + 5 * ε ^ 2) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set σ := ρ.comp (columnHom i j c hic hjc) with hσ
  have hσx : ∀ y w, σ (Multiplicative.ofAdd y) w =
      ρ (columnHom i j c hic hjc (Multiplicative.ofAdd y)) w := fun _ _ => rfl
  have key := norm_sub_isotypicProj_zero_sq_le σ v ε
    (by rw [hσx, columnHom_fst]; exact hε i c hic)
    (by rw [hσx, columnHom_snd]; exact hε j c hjc)
    (fun t => ρ (elementarySL i j t)) (fun t => ρ (elementarySL j i t))
    (fun t w => by
      rw [← rep_mul_apply, elementarySL_mul_neg hij, map_one, LinearIsometry.coe_one, id_eq])
    (fun t y w => by
      rw [hσx, hσx, ← rep_mul_apply, ← rep_mul_apply, elementarySL_conj_fst hij hic hjc]
      rfl)
    (fun t w => by
      rw [← rep_mul_apply, elementarySL_mul_neg hij.symm, map_one, LinearIsometry.coe_one,
        id_eq])
    (fun t y w => by
      rw [hσx, hσx, ← rep_mul_apply, ← rep_mul_apply, elementarySL_conj_snd hij hic hjc]
      rfl)
    (fun t ht => norm_rep_elementarySL_two_le ρ hij v ε (hε i j hij) t ht)
    (fun t ht => norm_rep_elementarySL_two_le ρ hij.symm v ε (hε j i hij.symm) t ht)
  have hq := norm_rep_sub_le_of_isotypicProj σ v x
  rw [hσx] at hq
  have hs : ‖v - isotypicProj σ 0 v‖ ≤ Real.sqrt (16 * ε * ‖v‖ + 5 * ε ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (v - isotypicProj σ 0 v))]
    exact Real.sqrt_le_sqrt key
  linarith

theorem norm_rep_elementarySL_le (v : 𝒦) (ε : ℝ)
    (hε : ∀ k l : Fin 3, k ≠ l → ‖ρ (elementarySL k l 1) v - v‖ ≤ ε) (k l : Fin 3) (t : ZMod p) :
    ‖ρ (elementarySL k l t) v - v‖ ≤ 2 * Real.sqrt (16 * ε * ‖v‖ + 5 * ε ^ 2) := by
  by_cases hkl : k = l
  · subst hkl
    simp [elementarySL]
  have c10 := norm_rep_columnHom_le ρ 1 2 0 (by decide) (by decide) (by decide) v ε hε (t, 0)
  have c20 := norm_rep_columnHom_le ρ 1 2 0 (by decide) (by decide) (by decide) v ε hε (0, t)
  have c01 := norm_rep_columnHom_le ρ 0 2 1 (by decide) (by decide) (by decide) v ε hε (t, 0)
  have c21 := norm_rep_columnHom_le ρ 0 2 1 (by decide) (by decide) (by decide) v ε hε (0, t)
  have c02 := norm_rep_columnHom_le ρ 0 1 2 (by decide) (by decide) (by decide) v ε hε (t, 0)
  have c12 := norm_rep_columnHom_le ρ 0 1 2 (by decide) (by decide) (by decide) v ε hε (0, t)
  rw [columnHom_fst] at c10 c01 c02
  rw [columnHom_snd] at c20 c21 c12
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hkl
    | exact c10
    | exact c20
    | exact c01
    | exact c21
    | exact c02
    | exact c12

theorem norm_rep_sub_le_of_isElementaryProduct (v : 𝒦) (γ : ℝ)
    (hγ : ∀ k l : Fin 3, ∀ t : ZMod p, ‖ρ (elementarySL k l t) v - v‖ ≤ γ) (n : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) (hg : IsElementaryProduct n g) :
    ‖ρ g v - v‖ ≤ n * γ := by
  obtain ⟨l, hl, -, rfl⟩ := hg
  have h0 : 0 ≤ γ := (norm_nonneg _).trans (hγ 0 0 0)
  have key : ∀ l : List (Fin 3 × Fin 3 × ZMod p),
      ‖ρ (l.map fun x => elementarySL x.1 x.2.1 x.2.2).prod v - v‖ ≤ l.length * γ := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      refine (norm_rep_mul_sub_le ρ _ _ v).trans ?_
      push_cast
      linarith [hγ x.1 x.2.1 x.2.2]
  refine (key l).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) h0

theorem norm_rep_elementarySL_one_le (v : 𝒦) :
    ∀ k l : Fin 3, k ≠ l → ‖ρ (elementarySL k l 1) v - v‖ ≤
      12 * max ‖ρ (elemA p) v - v‖ ‖ρ (cycB p) v - v‖ := by
  set β := max ‖ρ (elemA p) v - v‖ ‖ρ (cycB p) v - v‖ with hβ
  have ha : ‖ρ (elementarySL 0 1 1) v - v‖ ≤ β := by
    rw [← elemA_eq]
    exact le_max_left _ _
  have hb : ‖ρ (cycB p) v - v‖ ≤ β := le_max_right _ _
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans ha
  have hbi := norm_rep_inv_sub ρ (cycB p) v
  have e12 : elementarySL 1 2 1 = cycB p * elementarySL 0 1 1 * (cycB p)⁻¹ := by
    rw [cycB_mul_elementarySL_zero_one]
    group
  have e20 : elementarySL 2 0 1 = (cycB p)⁻¹ * elementarySL 0 1 1 * cycB p := by
    rw [mul_assoc, elementarySL_zero_one_mul_cycB]
    group
  have h12 : ‖ρ (elementarySL 1 2 1) v - v‖ ≤ 3 * β := by
    rw [e12]
    have h1 := norm_rep_mul_sub_le ρ (cycB p * elementarySL 0 1 1) (cycB p)⁻¹ v
    have h2 := norm_rep_mul_sub_le ρ (cycB p) (elementarySL 0 1 1) v
    linarith
  have h20 : ‖ρ (elementarySL 2 0 1) v - v‖ ≤ 3 * β := by
    rw [e20]
    have h1 := norm_rep_mul_sub_le ρ ((cycB p)⁻¹ * elementarySL 0 1 1) (cycB p) v
    have h2 := norm_rep_mul_sub_le ρ (cycB p)⁻¹ (elementarySL 0 1 1) v
    linarith
  have comm : ∀ x y z : Matrix.SpecialLinearGroup (Fin 3) (ZMod p), x * y = z * y * x →
      ‖ρ z v - v‖ ≤ 2 * ‖ρ x v - v‖ + 2 * ‖ρ y v - v‖ := by
    intro x y z h
    have hz : z = x * y * x⁻¹ * y⁻¹ := by
      rw [h]
      group
    rw [hz]
    have h1 := norm_rep_mul_sub_le ρ (x * y * x⁻¹) y⁻¹ v
    have h2 := norm_rep_mul_sub_le ρ (x * y) x⁻¹ v
    have h3 := norm_rep_mul_sub_le ρ x y v
    have h4 := norm_rep_inv_sub ρ x v
    have h5 := norm_rep_inv_sub ρ y v
    linarith
  have h02 := comm _ _ _ (elementarySL_commutator (R := ZMod p) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide))
  have h21 := comm _ _ _ (elementarySL_commutator (R := ZMod p) (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide))
  have h10 := comm _ _ _ (elementarySL_commutator (R := ZMod p) (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide))
  have f01 : ‖ρ (elementarySL 0 1 1) v - v‖ ≤ 12 * β := by linarith
  have f12 : ‖ρ (elementarySL 1 2 1) v - v‖ ≤ 12 * β := by linarith
  have f20 : ‖ρ (elementarySL 2 0 1) v - v‖ ≤ 12 * β := by linarith
  have f02 : ‖ρ (elementarySL 0 2 1) v - v‖ ≤ 12 * β := by linarith
  have f21 : ‖ρ (elementarySL 2 1 1) v - v‖ ≤ 12 * β := by linarith
  have f10 : ‖ρ (elementarySL 1 0 1) v - v‖ ≤ 12 * β := by linarith
  intro k l hkl
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hkl
    | exact f01
    | exact f12
    | exact f20
    | exact f02
    | exact f21
    | exact f10

theorem sl3SpectralGap : SL3SpectralGap := by
  intro p _ 𝒦 _ _ ρ v hv
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set β := max ‖ρ (elemA p) v - v‖ ‖ρ (cycB p) v - v‖ with hβ
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (le_max_left _ _)
  set ε := 12 * β with hε
  have hε0 : 0 ≤ ε := by positivity
  set γ := 2 * Real.sqrt (16 * ε * ‖v‖ + 5 * ε ^ 2) with hγ
  have hel := norm_rep_elementarySL_le ρ v ε (norm_rep_elementarySL_one_le ρ v)
  obtain ⟨g, hg⟩ := exists_two_mul_norm_sq_le ρ v hv
  have hgb := norm_rep_sub_le_of_isElementaryProduct ρ v γ hel 10 g (isElementaryProduct_ten g)
  have hγ2 : γ ^ 2 = 4 * (16 * ε * ‖v‖ + 5 * ε ^ 2) := by
    rw [hγ, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsq : ‖ρ g v - v‖ ^ 2 ≤ (10 * γ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by exact_mod_cast hgb) 2
  have hmain : 2 * ‖v‖ ^ 2 ≤ 400 * (16 * ε * ‖v‖ + 5 * ε ^ 2) := by
    nlinarith [hg, hsq, hγ2]
  have hv0 := norm_nonneg v
  by_contra hcon
  push Not at hcon
  have hlt : 3300 * ε < ‖v‖ := by
    rw [hε]
    linarith
  have e1 : 3300 * ε * ‖v‖ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hlt.le hv0
  have e2 : 3300 * ε * (3300 * ε) ≤ ‖v‖ * ‖v‖ :=
    mul_le_mul hlt.le hlt.le (by positivity) hv0
  have hpos : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hlt
  nlinarith

end

end B0174
