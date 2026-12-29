module

public import B0182.Range.Isotypic
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [CompactSpace A]
  [IsTopologicalAddGroup A]

omit [IsTopologicalAddGroup A] in
theorem exists_open_uniform_bound {f : A × A → ℂ} (hf : Continuous f)
    (hz : ∀ x, f (0, x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set A, IsOpen U ∧ 0 ∈ U ∧ ∀ u ∈ U, ∀ x, ‖f (u, x)‖ ≤ ε := by
  obtain ⟨U, V, hU, -, hu, hv, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : A))) isCompact_univ
    (isOpen_lt hf.norm (continuous_const (y := ε))) (by
      rintro ⟨a, x⟩ ⟨ha, -⟩
      change a = 0 at ha
      subst a
      change ‖f (0, x)‖ < ε
      rwa [hz, norm_zero])
  exact ⟨U, hU, hu rfl, fun u hU' x =>
    le_of_lt (h (Set.mk_mem_prod hU' (hv (Set.mem_univ x))))⟩

theorem exists_pos_le_expect_of_pos_on_open {f : A → ℝ} (hf : ∀ x, 0 ≤ f x)
    {U : Set A} (ho : IsOpen U) (hz : 0 ∈ U) {b : ℝ} (hb : 0 < b)
    (hU : ∀ x ∈ U, b ≤ f x) :
    ∃ s : Finset A, ∃ d : ℝ, 0 < d ∧ ∀ H : AddSubgroup A, ∀ [Fintype H],
      (↑s : Set A) ⊆ H → d ≤ 𝔼 h : H, f h := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun a : A => (a + ·) ⁻¹' U)
    (fun a => ho.preimage (continuous_const.add continuous_id))
    (fun x _ => Set.mem_iUnion.2 ⟨-x, show -x + x ∈ U by simpa using hz⟩)
  have hc : 0 < (s.card : ℝ) := by
    obtain ⟨a, ha, -⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ 0))
    exact_mod_cast card_pos.2 (show s.Nonempty from ⟨a, ha⟩)
  refine ⟨s, b / s.card, div_pos hb hc, ?_⟩
  intro H _ hH
  have he : ∀ a ∈ s, 𝔼 h : H, f (a + (h : A)) = 𝔼 h : H, f h :=
    fun a ha => Fintype.expect_equiv (Equiv.addLeft (⟨a, hH ha⟩ : H)) _ _ fun _ => rfl
  have hsum : (∑ a ∈ s, 𝔼 h : H, f (a + (h : A))) = (s.card : ℝ) * 𝔼 h : H, f h := by
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hc, mul_comm, ← hsum, ← expect_sum_comm]
  conv_lhs => rw [← expect_const (univ_nonempty (α := H)) b]
  refine expect_le_expect fun h _ => ?_
  obtain ⟨a, ha, hu⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (h : A)))
  exact (hU _ hu).trans (single_le_sum (f := fun a => f (a + (h : A))) (fun _ _ => hf _) ha)

variable [MeasurableSpace A] [BorelSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

theorem exists_pos_le_expect_correlation {g : A → ℂ} (hg : Continuous g)
    (he : 0 < ∫ x, ‖g x‖ ^ 2 ∂μ) :
    ∃ s : Finset A, ∃ d : ℝ, 0 < d ∧ ∀ H : AddSubgroup A, ∀ [Fintype H],
      (↑s : Set A) ⊆ H → d ≤ 𝔼 h : H, ‖∫ x, g ((h : A) + x) * conj (g x) ∂μ‖ ^ 2 := by
  let e := ∫ x, ‖g x‖ ^ 2 ∂μ
  let F : A → A → ℂ := fun u x => g (u + x) * conj (g x)
  have hF (u : A) : Continuous (F u) := by unfold F; fun_prop
  have hi (u : A) : Integrable (F u) μ := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (hF u).norm.continuousOn
    exact integrable_of_bound (hF u).measurable (C := M) fun x =>
      hM (Set.mem_image_of_mem _ (Set.mem_univ x))
  have hz : (∫ x, F 0 x ∂μ) = (e : ℂ) := by
    simp only [F, zero_add, Complex.mul_conj', e, ← Complex.ofReal_pow, integral_complex_ofReal]
  obtain ⟨U, ho, hu, hb⟩ := exists_open_uniform_bound
    (f := fun v : A × A => F v.1 v.2 - F 0 v.2) (by unfold F; fun_prop)
    (fun _ => sub_self _) (half_pos he)
  refine exists_pos_le_expect_of_pos_on_open (f := fun u => ‖∫ x, F u x ∂μ‖ ^ 2)
    (fun _ => sq_nonneg _) ho hu
    (sq_pos_of_pos (half_pos he)) fun u hm => pow_le_pow_left₀ (half_pos he).le ?_ 2
  have h : ‖(∫ x, F 0 x ∂μ) - ∫ x, F u x ∂μ‖ ≤ e / 2 := by
    rw [norm_sub_rev, ← integral_sub (hi u) (hi 0)]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => F u x - F 0 x)
      (ae_of_all _ (hb u hm))
  have h' := norm_sub_norm_le (∫ x, F 0 x ∂μ) (∫ x, F u x ∂μ)
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he] at h'
  rw [hz] at h
  change e / 2 ≤ ‖∫ x, F u x ∂μ‖
  have hl := sub_le_iff_le_add.mp (h'.trans h)
  exact le_of_add_le_add_left ((add_halves e).le.trans hl)

end B0182
