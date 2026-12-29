module

public import B0182.Range.Eigenfunction
public import B0182.HostKra.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

section Cube

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X]

theorem cubeProduct_fin_one (f : X → ℂ) (h : Fin 1 → Γ) (x : X) :
    cubeProduct f h x = f x * conj (f (h 0 +ᵥ x)) := by
  have e : ∀ y, cubeProduct f (Fin.elim0 : Fin 0 → Γ) y = f y := by
    intro y
    simp [cubeProduct]
  have hh : h = Fin.insertNth (α := fun _ => Γ) 0 (h 0) Fin.elim0 := by
    funext i
    rw [Fin.fin_one_eq_zero i, Fin.insertNth_apply_same]
  conv_lhs => rw [hh, cubeProduct_insertNth, e, e]

theorem isotypicProjection_one (H : AddSubgroup Γ) [Fintype H] (g : X → ℂ) :
    isotypicProjection H 1 g = orbitAverage H g := by
  funext x
  simp [isotypicProjection, orbitAverage]

theorem sum_finset_fin_two {M : Type*} [AddCommGroup M] (F : Finset (Fin 2) → M) :
    ∑ S : Finset (Fin 2), F S = F ∅ + F {0} + F {1} + F {0, 1} := by
  rw [show (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  abel

theorem toCircle_arg_mul_norm (z : ℂ) :
    (AddCircle.toCircle ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) * ‖z‖ = z := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have e : 2 * Real.pi / 1 * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp
  rw [e, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

end Cube

section MeanErgodic

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]
  [IsProbabilityMeasure μ]

theorem tendsto_integral_norm_sq_orbitAverage (herg : Statements.IsErgodicAction Γ μ)
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {u : X → ℂ} (hu : Measurable u) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) :
    Tendsto (fun n => ∫ x, ‖orbitAverage (E n) u x‖ ^ 2 ∂μ) atTop
      (𝓝 (‖∫ x, u x ∂μ‖ ^ 2)) := by
  have hL : ∀ n, MemLp (isotypicProjection (E n) 1 u) 2 μ := fun n =>
    memLp_two_of_bound (measurable_isotypicProjection (E n) 1 hu)
      (norm_isotypicProjection_le (E n) 1 hC)
  obtain ⟨G, hG, heig⟩ := exists_tendsto_isotypicProjection (μ := μ) E hE (fun _ => 1)
    (fun _ _ _ _ => rfl) hu hC hL
  have hinv : ∀ γ : Γ, (fun x => G (γ +ᵥ x)) =ᵐ[μ] G := by
    intro γ
    obtain ⟨N, hN⟩ := hcover γ
    filter_upwards [heig N ⟨γ, hN⟩] with x hx
    simpa using hx
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_isErgodicAction herg
    (Lp.stronglyMeasurable G).measurable hinv
  have h1 : MemLp (fun _ : X => (1 : ℂ)) 2 μ := memLp_const 1
  have hint : ∀ n, inner ℂ (h1.toLp _) ((hL n).toLp (isotypicProjection (E n) 1 u)) =
      ∫ x, u x ∂μ := by
    intro n
    rw [inner_toLp_toLp]
    simp only [map_one, mul_one]
    rw [isotypicProjection_one, integral_orbitAverage (E n) hu hC]
  have hlim : Tendsto (fun n => inner ℂ (h1.toLp _)
      ((hL n).toLp (isotypicProjection (E n) 1 u))) atTop (𝓝 (inner ℂ (h1.toLp _) G)) :=
    tendsto_const_nhds.inner hG
  have hcu : c = ∫ x, u x ∂μ := by
    have e1 : inner ℂ (h1.toLp _) G = ∫ x, u x ∂μ := by
      simp_rw [hint] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    rw [← e1, inner_toLp_left]
    simp only [map_one, mul_one]
    rw [integral_congr_ae hc]
    simp
  have hnorm : Tendsto (fun n => ‖(hL n).toLp (isotypicProjection (E n) 1 u)‖ ^ 2) atTop
      (𝓝 (‖G‖ ^ 2)) := hG.norm.pow 2
  have hGc : ∫ x, ‖G x‖ ^ 2 ∂μ = ∫ _x, ‖c‖ ^ 2 ∂μ :=
    integral_congr_ae (hc.mono fun x hx => by simp only [hx])
  have hG2 : ‖G‖ ^ 2 = ‖∫ x, u x ∂μ‖ ^ 2 := by
    rw [norm_sq_lp_eq_integral, hGc, ← hcu]
    simp
  rw [hG2] at hnorm
  refine hnorm.congr fun n => ?_
  rw [norm_sq_toLp_eq_integral, isotypicProjection_one]

theorem ghkPow_le_expect_norm_integral_sq (herg : Statements.IsErgodicAction Γ μ)
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (H : AddSubgroup Γ) [Fintype H] {f : X → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Statements.ghkPow (Γ := Γ) μ (1 + 1) f ≤
      𝔼 c : H, ‖∫ x, f ((c : Γ) +ᵥ x) * conj (f x) ∂μ‖ ^ 2 := by
  classical
  obtain ⟨N0, hN0⟩ := exists_le_of_finite_of_monotone E hE hcover H
  set A : Finset (Fin 1 → Γ) := Fintype.piFinset fun _ => carrierFinset H with hA
  have hbound : ∀ n, N0 ≤ n → Statements.ghkPow (Γ := Γ) μ (1 + 1) f ≤
      𝔼 h ∈ A, ∫ x, ‖orbitAverage (E n) (cubeProduct f h) x‖ ^ 2 ∂μ := by
    intro n hn
    refine (ghkPow_le_cubeAverage (E n) 1 hf hC).trans ?_
    rw [cubeAverage_eq_re]
    let S : Fin 2 → Finset Γ := ![carrierFinset H, carrierFinset (E n)]
    have hanti := cubeAverageOn_re_anti (μ := μ) S (fun _ => carrierFinset (E n)) 0 H (E n)
      (hN0.trans (hE hn)) rfl rfl (fun j => by fin_cases j; rfl) hf hC
    refine hanti.trans_eq ?_
    rw [cubeAverageOn_eq_of_subgroup S 1 (E n) rfl hf hC, Complex.ofReal_re]
    have hS1 : (fun j : Fin 1 => S (Fin.succAbove 1 j)) = fun _ => carrierFinset H := by
      funext j
      fin_cases j
      rfl
    rw [hS1]
  have hlim : Tendsto (fun n => 𝔼 h ∈ A, ∫ x, ‖orbitAverage (E n) (cubeProduct f h) x‖ ^ 2 ∂μ)
      atTop (𝓝 (𝔼 h ∈ A, ‖∫ x, cubeProduct f h x ∂μ‖ ^ 2)) := by
    simp_rw [Finset.expect_eq_sum_div_card]
    refine (tendsto_finsetSum _ fun h _ => ?_).div_const _
    exact tendsto_integral_norm_sq_orbitAverage herg E hE hcover (measurable_cubeProduct hf h)
      (norm_cubeProduct_le hC h)
  refine (ge_of_tendsto hlim (eventually_atTop.2 ⟨N0, hbound⟩)).trans_eq ?_
  refine expect_nbij' (fun h => if hh : h 0 ∈ H then (⟨h 0, hh⟩ : H) else 0)
    (fun c => fun _ => (c : Γ)) (fun _ _ => mem_univ _) (fun c _ => ?_) (fun h hh => ?_)
    (fun c _ => ?_) (fun h hh => ?_)
  · simp [hA, Fintype.mem_piFinset, mem_carrierFinset]
  · have h0 : h 0 ∈ H := (mem_carrierFinset H _).1 (Fintype.mem_piFinset.1 hh 0)
    funext j
    rw [Fin.fin_one_eq_zero j]
    simp [h0]
  · simp
  · have h0 : h 0 ∈ H := (mem_carrierFinset H _).1 (Fintype.mem_piFinset.1 hh 0)
    simp only [h0, ↓reduceDIte]
    have e : ∀ x, f x * conj (f (h 0 +ᵥ x)) = conj (f (h 0 +ᵥ x) * conj (f x)) := fun x => by
      rw [map_mul, Complex.conj_conj, mul_comm]
    simp_rw [cubeProduct_fin_one, e, integral_conj, Complex.norm_conj]

omit [IsProbabilityMeasure μ] in
theorem integral_norm_sq_isotypicProjection_le_of_le [IsFiniteMeasure μ] (H K : AddSubgroup Γ)
    [Fintype H] [Fintype K] (hHK : H ≤ K) (φ : AddChar K ℂ) {f : X → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, ‖isotypicProjection K φ f x‖ ^ 2 ∂μ ≤
      ∫ x, ‖isotypicProjection H (φ.compAddMonoidHom (AddSubgroup.inclusion hHK)) f x‖ ^ 2 ∂μ := by
  classical
  rw [← isotypicProjection_isotypicProjection_of_le H hHK (φ.compAddMonoidHom _) φ
    (fun _ => rfl) f]
  rw [integral_norm_sq_eq_sum K (measurable_isotypicProjection H _ hf)
    (norm_isotypicProjection_le H _ hC)]
  exact Finset.single_le_sum (f := fun φ' => ∫ x, ‖isotypicProjection K φ'
    (isotypicProjection H (φ.compAddMonoidHom (AddSubgroup.inclusion hHK)) f) x‖ ^ 2 ∂μ)
    (fun φ' _ => integral_nonneg fun x => by positivity) (mem_univ φ)

theorem exists_le_integral_norm_sq_isotypicProjection_of_ghkPow
    (herg : Statements.IsErgodicAction Γ μ) (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (H : AddSubgroup Γ) [Fintype H]
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ∃ ψ : AddChar H ℂ, Statements.ghkPow (Γ := Γ) μ (1 + 1) f ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖isotypicProjection H ψ f x‖ ^ 2 ∂μ := by
  obtain ⟨ψ, hψ⟩ := exists_le_integral_norm_sq_isotypicProjection (μ := μ) H hf hC
  exact ⟨ψ, (ghkPow_le_expect_norm_integral_sq herg E hE hcover H hf hC).trans hψ⟩

theorem exists_isPolynomial_one_of_ghkPow_pos (herg : Statements.IsErgodicAction Γ μ)
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {f : X → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C)
    (hpos : 0 < Statements.ghkPow (Γ := Γ) μ (1 + 1) f) :
    ∃ P : X → UnitAddCircle, Statements.IsPolynomial Γ μ 1 P ∧
      ∫ x, f x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ ≠ 0 := by
  classical
  set a := Statements.ghkPow (Γ := Γ) μ (1 + 1) f with ha
  obtain ⟨ψ, hψ⟩ := exists_forall_mem_of_restrict
    (fun n N h (φ : AddChar (E N) ℂ) => φ.compAddMonoidHom (AddSubgroup.inclusion (hE h)))
    (fun n φ => by ext y; rfl) (fun n l N h1 h2 φ => by ext y; rfl)
    (fun n => {φ | a ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖isotypicProjection (E n) φ f x‖ ^ 2 ∂μ})
    (fun n => exists_le_integral_norm_sq_isotypicProjection_of_ghkPow herg E hE hcover (E n)
      hf hC)
    (fun n N h φ hφ => le_trans hφ (mul_le_mul_of_nonneg_left
      (integral_norm_sq_isotypicProjection_le_of_le (E n) (E N) (hE h) φ hf hC)
      (integral_nonneg fun x => by positivity)))
  have hcompat : ∀ n N (h : n ≤ N) (y : E n),
      ψ N (AddSubgroup.inclusion (hE h) y) = ψ n y := fun n N h y =>
    congrArg (fun φ : AddChar (E n) ℂ => φ y) ((hψ n).2 N h)
  have hum : ∀ n, Measurable (isotypicProjection (E n) (ψ n) f) := fun n =>
    measurable_isotypicProjection (E n) (ψ n) hf
  have huC : ∀ n x, ‖isotypicProjection (E n) (ψ n) f x‖ ≤ C := fun n =>
    norm_isotypicProjection_le (E n) (ψ n) hC
  have hL : ∀ n, MemLp (isotypicProjection (E n) (ψ n) f) 2 μ := fun n =>
    memLp_two_of_bound (hum n) (huC n)
  obtain ⟨G, hG, heig⟩ := exists_tendsto_isotypicProjection (μ := μ) E hE ψ hcompat hf hC hL
  have hF : MemLp f 2 μ := memLp_two_of_bound hf hC
  have hUF : ∀ n, inner ℂ ((hL n).toLp (isotypicProjection (E n) (ψ n) f)) (hF.toLp f) =
      inner ℂ ((hL n).toLp (isotypicProjection (E n) (ψ n) f))
        ((hL n).toLp (isotypicProjection (E n) (ψ n) f)) := by
    intro n
    rw [inner_toLp_toLp, inner_toLp_toLp]
    exact integral_mul_conj_isotypicProjection (E n) (ψ n) hf hC
  have hGF : inner ℂ G (hF.toLp f) = inner ℂ G G := by
    have t1 : Tendsto (fun n => inner ℂ ((hL n).toLp (isotypicProjection (E n) (ψ n) f))
        (hF.toLp f)) atTop (𝓝 (inner ℂ G (hF.toLp f))) := hG.inner tendsto_const_nhds
    have t2 : Tendsto (fun n => inner ℂ ((hL n).toLp (isotypicProjection (E n) (ψ n) f))
        ((hL n).toLp (isotypicProjection (E n) (ψ n) f))) atTop (𝓝 (inner ℂ G G)) :=
      hG.inner hG
    simp_rw [hUF] at t1
    exact tendsto_nhds_unique t1 t2
  have hGpos : a ≤ (∫ x, ‖f x‖ ^ 2 ∂μ) * ‖G‖ ^ 2 := by
    refine ge_of_tendsto' ((hG.norm.pow 2).const_mul _) fun n => ?_
    rw [norm_sq_toLp_eq_integral]
    exact (hψ n).1
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hGpos
    have : (∫ x, ‖f x‖ ^ 2 ∂μ) * (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith
  have hcorr : ∫ x, f x * conj (G x) ∂μ ≠ 0 := by
    rw [← inner_toLp_right G hF, hGF]
    exact inner_self_ne_zero.2 hG0
  have hGm : Measurable (G : X → ℂ) := (Lp.stronglyMeasurable G).measurable
  let χ : Γ → ℂ := fun γ => ψ (Nat.find (hcover γ)) ⟨γ, Nat.find_spec (hcover γ)⟩
  have hχ : ∀ N γ (hγ : γ ∈ E N), χ γ = ψ N ⟨γ, hγ⟩ := by
    intro N γ hγ
    have hle : Nat.find (hcover γ) ≤ N := Nat.find_min' _ hγ
    exact (hcompat (Nat.find (hcover γ)) N hle ⟨γ, Nat.find_spec (hcover γ)⟩).symm
  have heigχ : ∀ γ : Γ, (fun x => G (γ +ᵥ x)) =ᵐ[μ] fun x => χ γ * G x := fun γ =>
    heig (Nat.find (hcover γ)) ⟨γ, Nat.find_spec (hcover γ)⟩
  have hχmul : ∀ γ δ : Γ, χ (γ + δ) = χ γ * χ δ := by
    intro γ δ
    obtain ⟨N1, hN1⟩ := hcover γ
    obtain ⟨N2, hN2⟩ := hcover δ
    have h1 : γ ∈ E (max N1 N2) := hE (le_max_left _ _) hN1
    have h2 : δ ∈ E (max N1 N2) := hE (le_max_right _ _) hN2
    rw [hχ _ _ h1, hχ _ _ h2, hχ _ _ (add_mem h1 h2), ← AddChar.map_add_eq_mul]
    rfl
  have hχnorm : ∀ γ : Γ, ‖χ γ‖ = 1 := fun γ => AddChar.norm_apply _ _
  have hinvn : ∀ γ : Γ, (fun x => ((‖G (γ +ᵥ x)‖ : ℝ) : ℂ)) =ᵐ[μ] fun x => ((‖G x‖ : ℝ) : ℂ) := by
    intro γ
    filter_upwards [heigχ γ] with x hx
    simp only [hx, norm_mul, hχnorm, one_mul]
  obtain ⟨c', hc'⟩ := exists_ae_eq_const_of_isErgodicAction herg
    (Complex.measurable_ofReal.comp hGm.norm) hinvn
  set c : ℝ := c'.re with hcdef
  have hcn : ∀ᵐ x ∂μ, ‖G x‖ = c := by
    filter_upwards [hc'] with x hx
    have := congrArg Complex.re hx
    simpa using this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hcorr
    rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · filter_upwards [hcn] with x hx
      rw [h0, norm_eq_zero] at hx
      simp [hx]
  set P : X → UnitAddCircle := fun x =>
    ((Complex.arg (G x) / (2 * Real.pi) : ℝ) : UnitAddCircle) with hPdef
  have hPm : Measurable P :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
      ((Complex.measurable_arg.comp hGm).div_const _)
  have hPG : ∀ y, (AddCircle.toCircle (P y) : ℂ) * ‖G y‖ = G y := fun y =>
    toCircle_arg_mul_norm (G y)
  have hshift : ∀ γ : Γ, ∀ᵐ x ∂μ, (AddCircle.toCircle (P (γ +ᵥ x)) : ℂ) =
      χ γ * AddCircle.toCircle (P x) := by
    intro γ
    filter_upwards [heigχ γ, hcn] with x hx hxc
    have hn : ‖G (γ +ᵥ x)‖ = c := by rw [hx, norm_mul, hχnorm, one_mul, hxc]
    have e1 := hPG (γ +ᵥ x)
    have e2 := hPG x
    rw [hn] at e1
    rw [hxc] at e2
    have hc0' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0
    apply mul_right_cancel₀ hc0'
    rw [e1, hx, ← e2]
    ring
  refine ⟨P, ⟨hPm, fun γ => ?_⟩, ?_⟩
  · filter_upwards [hshift (γ 0), hshift (γ 1), hshift (γ 0 + γ 1)] with x h0 h1 h01
    rw [sum_finset_fin_two]
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.ext
    simp only [Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), Finset.card_empty,
      Finset.card_singleton, Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide), zero_vadd,
      AddCircle.toCircle_add, AddCircle.toCircle_zsmul, AddCircle.toCircle_zero, Circle.coe_mul,
      Circle.coe_zpow, Circle.coe_one]
    rw [h0, h1, h01, hχmul]
    have hne : (AddCircle.toCircle (P x) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hχ0 : χ (γ 0) ≠ 0 := by
      intro h
      have := hχnorm (γ 0)
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hχ1 : χ (γ 1) ≠ 0 := by
      intro h
      have := hχnorm (γ 1)
      rw [h, norm_zero] at this
      exact zero_ne_one this
    norm_num
    field_simp
  · intro hzero
    apply hcorr
    have e : ∀ᵐ x ∂μ, f x * conj (G x) = (f x * conj (AddCircle.toCircle (P x) : ℂ)) * c := by
      filter_upwards [hcn] with x hx
      rw [← hPG x, hx, map_mul, Complex.conj_ofReal]
      ring
    rw [integral_congr_ae e, integral_mul_const, hzero, zero_mul]

end MeanErgodic

end B0182
