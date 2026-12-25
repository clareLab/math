module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

noncomputable section

namespace B0123

open Filter Topology Set

theorem eq_of_locallyConstant_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, f y = f x) : f b = f a := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt f 0 x := fun x hx =>
    (hasDerivAt_const x (f x)).congr_of_eventuallyEq (hloc x hx)
  have := constant_of_has_deriv_right_zero (f := f) (a := a) (b := b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) b (right_mem_Icc.mpr hab)
  exact this

theorem abs_sub_le_sum_jumps {f m : ℝ → ℝ} {E : Set ℝ} (n : ℕ) :
    ∀ a b : ℝ, a ≤ b → a ∉ E → b ∉ E → ∀ S : Finset ℝ, S.card = n →
      (↑S : Set ℝ) = E ∩ Ioo a b →
      (∀ x ∈ Icc a b, x ∉ E → ∀ᶠ y in 𝓝 x, f y = f x) →
      (∀ x ∈ S, ∃ c₁ c₂ : ℝ, (∀ᶠ y in 𝓝[<] x, f y = c₁) ∧ (∀ᶠ y in 𝓝[>] x, f y = c₂) ∧
        |c₂ - c₁| ≤ m x) →
      |f b - f a| ≤ ∑ x ∈ S, m x := by
  induction n with
  | zero =>
    intro a b hab ha hb S hS hSE hloc _
    rw [Finset.card_eq_zero] at hS
    subst hS
    have hE : ∀ x ∈ Icc a b, x ∉ E := by
      intro x hx hxE
      rcases eq_or_lt_of_le hx.1 with h | h
      · exact ha (h ▸ hxE)
      rcases eq_or_lt_of_le hx.2 with h' | h'
      · exact hb (h' ▸ hxE)
      have : x ∈ (↑(∅ : Finset ℝ) : Set ℝ) := by rw [hSE]; exact ⟨hxE, h, h'⟩
      simp at this
    rw [eq_of_locallyConstant_Icc hab fun x hx => hloc x hx (hE x hx), sub_self, abs_zero]
    simp
  | succ n ih =>
    intro a b hab ha hb S hS hSE hloc hjump
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set x₁ := S.max' hne with hx₁
    have hx₁S : x₁ ∈ S := S.max'_mem hne
    have hx₁E : x₁ ∈ E ∩ Ioo a b := by rw [← hSE]; exact hx₁S
    obtain ⟨c₁, c₂, h₁, h₂, hm⟩ := hjump x₁ hx₁S
    set S' := S.erase x₁ with hS'
    have hfinpos : ∃ ε > 0, ∀ y ∈ S', y < x₁ - ε := by
      by_cases hS'e : S'.Nonempty
      · refine ⟨(x₁ - S'.max' hS'e) / 2, ?_, fun y hy => ?_⟩
        · have h1 := S'.max'_mem hS'e
          have h2 : S'.max' hS'e ≠ x₁ := (Finset.mem_erase.mp h1).1
          have h3 : S'.max' hS'e ≤ x₁ := S.le_max' _ (Finset.mem_erase.mp h1).2
          have : S'.max' hS'e < x₁ := lt_of_le_of_ne h3 h2
          linarith
        · have := S'.le_max' y hy
          have h1 := S'.max'_mem hS'e
          have h2 : S'.max' hS'e ≠ x₁ := (Finset.mem_erase.mp h1).1
          have h3 : S'.max' hS'e ≤ x₁ := S.le_max' _ (Finset.mem_erase.mp h1).2
          have : S'.max' hS'e < x₁ := lt_of_le_of_ne h3 h2
          linarith
      · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hS'e⟩
    obtain ⟨ε₀, hε₀, hε₀S⟩ := hfinpos
    obtain ⟨ε₁, hε₁, hε₁f⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp h₁)
    obtain ⟨ε₂, hε₂, hε₂f⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp h₂)
    set ε := min (min ε₀ ε₁) (min ε₂ (min (x₁ - a) (b - x₁))) / 2 with hε
    have hxa : a < x₁ := hx₁E.2.1
    have hxb : x₁ < b := hx₁E.2.2
    have hε0 : 0 < ε := by
      simp only [hε]
      have := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ (lt_min (sub_pos.mpr hxa) (sub_pos.mpr hxb)))
      linarith
    have hεle : 2 * ε ≤ min (min ε₀ ε₁) (min ε₂ (min (x₁ - a) (b - x₁))) := by
      simp only [hε]
      linarith
    have hε₀' : ε < ε₀ := by
      have : min (min ε₀ ε₁) (min ε₂ (min (x₁ - a) (b - x₁))) ≤ ε₀ :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hε₁' : ε < ε₁ := by
      have : min (min ε₀ ε₁) (min ε₂ (min (x₁ - a) (b - x₁))) ≤ ε₁ :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hε₂' : ε < ε₂ := by
      have : min (min ε₀ ε₁) (min ε₂ (min (x₁ - a) (b - x₁))) ≤ ε₂ :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hεa : ε < x₁ - a := by
      have : min (min ε₀ ε₁) (min ε₂ (min (x₁ - a) (b - x₁))) ≤ x₁ - a :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hεb : ε < b - x₁ := by
      have : min (min ε₀ ε₁) (min ε₂ (min (x₁ - a) (b - x₁))) ≤ b - x₁ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    set c := x₁ - ε with hc
    have hcE : c ∉ E := by
      intro hcE'
      have hcS : c ∈ S := by
        have : c ∈ E ∩ Ioo a b := ⟨hcE', by linarith, by linarith⟩
        rw [← hSE] at this
        exact this
      have hcS' : c ∈ S' := Finset.mem_erase.mpr ⟨by linarith, hcS⟩
      have := hε₀S c hcS'
      linarith
    have hfc : f c = c₁ := hε₁f c
      (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      (by show c < x₁; linarith)
    have hfb : f b = c₂ := by
      set d := x₁ + ε with hd
      have hfd : f d = c₂ := hε₂f d
        (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        (by show x₁ < d; linarith)
      have hdb : d ≤ b := by linarith
      have hE' : ∀ x ∈ Icc d b, x ∉ E := by
        intro x hx hxE
        rcases eq_or_lt_of_le hx.2 with h' | h'
        · exact hb (h' ▸ hxE)
        have : x ∈ S := by
          have : x ∈ E ∩ Ioo a b := ⟨hxE, by linarith [hx.1], h'⟩
          rw [← hSE] at this
          exact this
        have := S.le_max' x this
        linarith [hx.1]
      rw [eq_of_locallyConstant_Icc hdb fun x hx =>
        hloc x ⟨by linarith [hx.1], hx.2⟩ (hE' x hx), hfd]
    have hS'card : S'.card = n := by rw [hS', Finset.card_erase_of_mem hx₁S, hS]; rfl
    have hS'E : (↑S' : Set ℝ) = E ∩ Ioo a c := by
      ext y
      simp only [hS', Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_singleton_iff,
        mem_inter_iff, mem_Ioo]
      constructor
      · rintro ⟨hyS, hyx⟩
        have h1 : y ∈ E ∩ Ioo a b := by rw [← hSE]; exact hyS
        refine ⟨h1.1, h1.2.1, ?_⟩
        have := hε₀S y (Finset.mem_erase.mpr ⟨hyx, hyS⟩)
        linarith
      · rintro ⟨hyE, hya, hyc⟩
        have : y ∈ E ∩ Ioo a b := ⟨hyE, hya, by linarith⟩
        rw [← hSE] at this
        exact ⟨this, by linarith⟩
    have hrec := ih a c (by linarith) ha hcE S' hS'card hS'E
      (fun x hx hxE => hloc x ⟨hx.1, by linarith [hx.2]⟩ hxE)
      (fun x hx => hjump x (Finset.mem_of_mem_erase hx))
    rw [← Finset.add_sum_erase S m hx₁S]
    calc |f b - f a| = |(f b - f c) + (f c - f a)| := by ring_nf
      _ ≤ |f b - f c| + |f c - f a| := abs_add_le _ _
      _ ≤ m x₁ + ∑ x ∈ S', m x := by
          refine add_le_add ?_ hrec
          rw [hfb, hfc]
          exact hm

end B0123
