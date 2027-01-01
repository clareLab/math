module

public import B0206.Optimal.James
public import B0206.Optimal.Hilbert
public import B0206.Optimal.Numerics
public import B0206.Defs.Targets
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

namespace B0206.Optimal

open Real Module

theorem not_localEuclideanLE_of_lt_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : D < 1) : ¬ LocalEuclideanLE X n D := by
  intro hLE
  have hF : finrank ℝ (ℝ ∙ x) = 1 := finrank_span_singleton hx
  obtain ⟨T, hT⟩ := hLE (ℝ ∙ x) hF.ge (hF.le.trans hn)
  have hy := hT ⟨x, Submodule.mem_span_singleton_self x⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [← Submodule.norm_coe] at hy
  nlinarith [hy.1, hy.2]

theorem exists_ne_zero_of_not_superReflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ SuperReflexive X) : ∃ x : X, x ≠ 0 := by
  by_contra h
  push Not at h
  apply hX
  intro Z _ _ _ hfr
  have hZ : ∀ z : Z, z = 0 := by
    intro z
    have hfd : FiniteDimensional ℝ (ℝ ∙ z) := FiniteDimensional.span_singleton ℝ z
    obtain ⟨T, hT⟩ := hfr (ℝ ∙ z) hfd 1 one_pos
    have h1 := (hT ⟨z, Submodule.mem_span_singleton_self z⟩).1
    rw [h (T _), norm_zero] at h1
    simpa using h1
  intro Φ
  refine ⟨0, ?_⟩
  ext ξ
  have hξ : ξ = 0 := by
    ext z
    rw [hZ z, map_zero, zero_apply]
  rw [hξ, map_zero, map_zero]

theorem hilbertForm_james {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : Fin n → E) (θ : ℝ) (hab : ∀ i j, inner ℝ (a i) (b j) = if j ≤ i then θ else 0) :
    hilbertForm a b = θ * strictLowerSum n := by
  rw [hilbertForm, strictLowerSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hab]
  rcases lt_trichotomy l k with hlk | rfl | hkl
  · have hne : ((k : ℕ) - (l : ℕ) : ℤ) ≠ 0 := by
      have : (l : ℕ) < k := hlk
      omega
    rw [ite_eq_left hlk.le, ite_eq_left hlk, hilbertKernel, ite_eq_right hne]
    push_cast
    ring
  · simp [hilbertKernel]
  · rw [ite_eq_right (not_le.2 hkl), ite_eq_right (not_lt.2 hkl.le), mul_zero, mul_zero]

theorem mul_log_le_of_james {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (hfr : FinitelyRepresentable Z X)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) (x : Fin n → Z) (ξ : Fin n → StrongDual ℝ Z)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (hxξ : ∀ i j, ξ j (x i) = if j ≤ i then θ else 0) {D η : ℝ} (hη : 0 < η)
    (hD : LocalEuclideanLE X n D) : θ * (n * (log n - 1)) ≤ π * n * (D * (1 + η)) := by
  set E : Submodule ℝ Z := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  obtain ⟨T, hT⟩ := hfr E inferInstance η hη
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    have h1 := (hT e).1
    rw [he, norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  let F : Submodule ℝ X := LinearMap.range T
  have hFE : finrank ℝ F = finrank ℝ E := LinearMap.finrank_range_of_inj hTinj
  let x0 : Fin n := ⟨0, hn⟩
  have hx0 : x x0 ≠ 0 := by
    intro h0
    have h := hxξ x0 x0
    rw [h0, map_zero, ite_eq_left le_rfl] at h
    exact hθ.ne h
  have hEpos : 1 ≤ finrank ℝ E := by
    refine Nat.one_le_iff_ne_zero.2 fun h => hx0 ?_
    have hbot := Submodule.finrank_eq_zero.1 h
    have hmem : x x0 ∈ E := Submodule.subset_span (Set.mem_range_self x0)
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℝ).1 hmem
  have hEn : finrank ℝ E ≤ n := by
    have h : Set.finrank ℝ (Set.range x) ≤ Fintype.card (Fin n) := finrank_range_le_card x
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨S, hS⟩ := hD F (hFE ▸ hEpos) (hFE ▸ hEn)
  let U : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := S ∘ₗ T.rangeRestrict
  have hU : ∀ e, ‖e‖ ≤ ‖U e‖ ∧ ‖U e‖ ≤ D * (1 + η) * ‖e‖ := by
    intro e
    have h1 := hT e
    have h2 := hS (T.rangeRestrict e)
    have h3 : ‖T.rangeRestrict e‖ = ‖T e‖ := rfl
    rw [h3] at h2
    refine ⟨h1.1.trans h2.1, h2.2.trans ?_⟩
    have hD0 : 0 ≤ D := by
      by_contra hneg
      push Not at hneg
      have hx0' : (⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩ : E) ≠ 0 := by
        intro h
        exact hx0 (congrArg Subtype.val h)
      have hp := norm_pos_iff.2 hx0'
      have := hT ⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩
      have h4 := hS (T.rangeRestrict ⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩)
      have h5 : ‖T.rangeRestrict ⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩‖ =
          ‖T ⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩‖ := rfl
      rw [h5] at h4
      nlinarith [this.1, h4.1, h4.2, norm_nonneg (S (T.rangeRestrict
        ⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩))]
    calc D * ‖T e‖ ≤ D * ((1 + η) * ‖e‖) := mul_le_mul_of_nonneg_left h1.2 hD0
      _ = D * (1 + η) * ‖e‖ := by ring
  have hUinj : Function.Injective U := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    have h1 := (hU e).1
    rw [he, norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hdim : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F))) := by
    rw [finrank_euclideanSpace_fin]
    exact hFE.symm
  have hUsurj : Function.Surjective U :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hUinj
  let Ue : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) := LinearEquiv.ofBijective U ⟨hUinj, hUsurj⟩
  have hUe : ∀ v, U (Ue.symm v) = v := fun v => Ue.apply_symm_apply v
  let φ : Fin n → EuclideanSpace ℝ (Fin (finrank ℝ F)) →ₗ[ℝ] ℝ := fun j =>
    ((ξ j : Z →L[ℝ] ℝ) : Z →ₗ[ℝ] ℝ) ∘ₗ E.subtype ∘ₗ (Ue.symm : _ →ₗ[ℝ] E)
  have hφ : ∀ j v, ‖φ j v‖ ≤ 1 * ‖v‖ := by
    intro j v
    have h1 := (ξ j).le_opNorm ((Ue.symm v : E) : Z)
    have h2 := (hU (Ue.symm v)).1
    rw [hUe] at h2
    calc ‖φ j v‖ = ‖ξ j ((Ue.symm v : E) : Z)‖ := rfl
      _ ≤ ‖ξ j‖ * ‖((Ue.symm v : E) : Z)‖ := h1
      _ ≤ 1 * ‖v‖ := mul_le_mul (hξ j) h2 (norm_nonneg _) zero_le_one
  let b : Fin n → EuclideanSpace ℝ (Fin (finrank ℝ F)) := fun j =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F)))).symm
      ((φ j).mkContinuous 1 (hφ j))
  have hb : ∀ j, ‖b j‖ ≤ 1 := by
    intro j
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one (hφ j)
  let a : Fin n → EuclideanSpace ℝ (Fin (finrank ℝ F)) := fun i =>
    U ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hab : ∀ i j, inner ℝ (a i) (b j) = if j ≤ i then θ else 0 := by
    intro i j
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply]
    have hsymm : Ue.symm (a i) = ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ :=
      Ue.symm_apply_apply _
    change ξ j ((Ue.symm (a i) : E) : Z) = _
    rw [hsymm]
    exact hxξ i j
  set c := D * (1 + η)
  have hc : 0 < c := by
    have h := hU ⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩
    have hp : 0 < ‖(⟨x x0, Submodule.subset_span (Set.mem_range_self x0)⟩ : E)‖ := by
      rw [← Submodule.norm_coe]
      exact norm_pos_iff.2 hx0
    by_contra hle
    push Not at hle
    nlinarith [h.1, h.2]
  have ha : ∀ i, ‖a i‖ ≤ c := by
    intro i
    have h := (hU ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩).2
    rw [← Submodule.norm_coe] at h
    calc ‖a i‖ ≤ c * ‖x i‖ := h
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hx i) hc.le
      _ = c := mul_one c
  have hform := hilbertForm_le (fun k => c⁻¹ • a k) (fun l => (1 : ℝ) • b l)
  rw [hilbertForm_smul,
    hilbertForm_james a b θ hab] at hform
  have hsa : ∑ k : Fin n, ‖c⁻¹ • a k‖ ^ 2 ≤ n := by
    calc ∑ k : Fin n, ‖c⁻¹ • a k‖ ^ 2 ≤ ∑ _k : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
          have h1 : c⁻¹ * ‖a k‖ ≤ 1 := by
            rw [inv_mul_le_iff₀ hc, mul_one]
            exact ha k
          have h0 : 0 ≤ c⁻¹ * ‖a k‖ := by positivity
          nlinarith
      _ = n := by simp
  have hsb : ∑ l : Fin n, ‖(1 : ℝ) • b l‖ ^ 2 ≤ n := by
    calc ∑ l : Fin n, ‖(1 : ℝ) • b l‖ ^ 2 ≤ ∑ _l : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [one_smul]
          have h1 := hb l
          have h0 := norm_nonneg (b l)
          nlinarith
      _ = n := by simp
  have hS' := mul_log_sub_one_le_strictLowerSum n
  have hπ := pi_pos
  have key : c⁻¹ * 1 * (θ * strictLowerSum n) ≤ π * n := by
    calc _ ≤ _ := hform
      _ ≤ π / 2 * (n + n) := by gcongr
      _ = π * n := by ring
  rw [mul_one, inv_mul_le_iff₀ hc] at key
  calc θ * (n * (log n - 1)) ≤ θ * strictLowerSum n := mul_le_mul_of_nonneg_left hS' hθ.le
    _ ≤ c * (π * n) := key
    _ = π * n * (D * (1 + η)) := by ring

theorem nonSuperReflexiveLogLowerBound : Statements.NonSuperReflexiveLogLowerBound := by
  refine ⟨log_succ_div_five_le, fun X _ _ _ hX n hn D hD hLE => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne_zero_of_not_superReflexive hX
  rcases lt_or_ge D 1 with hD1 | hD1
  · exact not_localEuclideanLE_of_lt_one hx hn hD1 hLE
  have hDL : D < (log n - 1) / π := by
    rcases lt_max_iff.1 hD with h | h
    · linarith
    · exact h
  have hπ := pi_pos
  set L := (log n - 1) / π with hLdef
  have hL : 0 < L := by linarith
  simp only [SuperReflexive, not_forall] at hX
  obtain ⟨Z, _, _, _, hfr, hnr⟩ := hX
  set r := D / L with hrdef
  have hr0 : 0 < r := div_pos (by linarith) hL
  have hr1 : r < 1 := (div_lt_one hL).2 hDL
  set θ := (1 + r) / 2 with hθdef
  set η := (1 - r) / 4 with hηdef
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hη : 0 < η := by linarith
  obtain ⟨xs, ξs, hxs, hξs, hxξ⟩ := james_finite hnr hθ0 hθ1 n
  have h := mul_log_le_of_james hfr hn hθ0 xs ξs hxs hξs hxξ hη hLE
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : log n - 1 = L * π := by
    rw [hLdef]
    field_simp
  have hD' : D = r * L := by
    rw [hrdef]
    field_simp
  rw [hlog, hD'] at h
  have h2 : θ * L ≤ r * L * (1 + η) := by
    have h3 : π * n * (θ * L) ≤ π * n * (r * L * (1 + η)) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h4 : θ ≤ r * (1 + η) := by nlinarith
  nlinarith [mul_pos hr0 (sub_pos.2 hr1)]

end B0206.Optimal
