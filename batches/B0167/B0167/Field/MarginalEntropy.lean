module

public import B0167.Field.Pinning
public import B0167.Permanent.SiteEntropy

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ} {k : Fin s → ℕ}

theorem classMass_restrictCompl_eq_sum_fibre {G : (Fin n → Fin s) → ℝ}
    (hG : ∀ σ, G σ ≠ 0 → σ ∈ colourings k) (B : Finset (Fin n)) (c : Fin s)
    (σ₀ : Fin n → Fin s) :
    classMass B c G (restrictCompl B c σ₀) = ∑ σ ∈ fibre k B (restrictCompl B c σ₀), G σ := by
  unfold classMass
  rw [← Finset.sum_filter]
  refine (Finset.sum_subset (fun ρ hρ => mem_filter.2 ⟨mem_univ _,
    (restrictCompl_eq_iff_agree).2 (mem_filter.1 hρ).2⟩) fun ρ hρ hρ' => ?_).symm
  by_contra hne
  exact hρ' (mem_filter.2 ⟨hG ρ hne, (restrictCompl_eq_iff_agree).1 (mem_filter.1 hρ).2⟩)

theorem classMass_eq_zero_of_not_exists {G : (Fin n → Fin s) → ℝ} {B : Finset (Fin n)}
    {c : Fin s} {τ : Fin n → Fin s} (h : ¬ ∃ σ, restrictCompl B c σ = τ) :
    classMass B c G τ = 0 := by
  unfold classMass
  exact Finset.sum_eq_zero fun σ _ => ite_eq_right fun h' => h ⟨σ, h'⟩

theorem classMass_mul_condLaw {G : (Fin n → Fin s) → ℝ} (hG0 : ∀ σ, 0 ≤ G σ)
    (hG : ∀ σ, G σ ≠ 0 → σ ∈ colourings k) (B : Finset (Fin n)) (c : Fin s)
    (σ₀ σ : Fin n → Fin s) :
    classMass B c G (restrictCompl B c σ₀) * condLaw G (fibre k B (restrictCompl B c σ₀)) σ =
      if restrictCompl B c σ = restrictCompl B c σ₀ then G σ else 0 := by
  rw [classMass_restrictCompl_eq_sum_fibre hG]
  unfold condLaw
  by_cases hσ : σ ∈ fibre k B (restrictCompl B c σ₀)
  · rw [ite_eq_left hσ, ite_eq_left ((restrictCompl_eq_iff_agree).2 (mem_filter.1 hσ).2)]
    by_cases hS : ∑ σ' ∈ fibre k B (restrictCompl B c σ₀), G σ' = 0
    · have h0 : G σ = 0 := le_antisymm
        (hS ▸ Finset.single_le_sum (fun σ' _ => hG0 σ') hσ) (hG0 σ)
      rw [hS, h0]
      simp
    · field_simp
  · rw [ite_eq_right hσ, mul_zero]
    split_ifs with h
    · by_contra hne
      exact hσ (mem_filter.2 ⟨hG σ (Ne.symm hne), (restrictCompl_eq_iff_agree).1 h⟩)
    · rfl

theorem classMass_mul_siteMarginal {G : (Fin n → Fin s) → ℝ} (hG0 : ∀ σ, 0 ≤ G σ)
    (hG : ∀ σ, G σ ≠ 0 → σ ∈ colourings k) (B : Finset (Fin n)) (c : Fin s) (x : Fin n)
    (τ : Fin n → Fin s) (a : Fin s) :
    classMass B c G τ * siteMarginal (condLaw G (fibre k B τ)) x a =
      siteClassMass B c G x (τ, a) := by
  by_cases hrec : ∃ σ₀, restrictCompl B c σ₀ = τ
  · obtain ⟨σ₀, rfl⟩ := hrec
    unfold siteMarginal siteClassMass
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hx : σ x = a
    · rw [ite_eq_left hx, classMass_mul_condLaw hG0 hG]
      by_cases hr : restrictCompl B c σ = restrictCompl B c σ₀
      · simp [hr, hx]
      · simp [hr]
    · simp [hx]
  · rw [classMass_eq_zero_of_not_exists hrec, zero_mul]
    unfold siteClassMass
    exact (Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => hrec ⟨σ, h.1⟩).symm

theorem log_ratio_sub_log_ratio {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : log (a / c) - log (b / d) = log ((a / b) / (c / d)) := by
  rw [Real.log_div ha.ne' hc.ne', Real.log_div hb.ne' hd.ne',
    Real.log_div (div_pos ha hb).ne' (div_pos hc hd).ne', Real.log_div ha.ne' hb.ne',
    Real.log_div hc.ne' hd.ne']
  ring

section Laws

variable {μ ν : (Fin n → Fin s) → ℝ} (hμ0 : ∀ σ, 0 ≤ μ σ) (hν0 : ∀ σ, 0 ≤ ν σ)
  (hμc : ∀ σ, μ σ ≠ 0 → σ ∈ colourings k) (hνμ : ∀ σ, μ σ = 0 → ν σ = 0)

include hμ0 hν0 hμc hνμ

theorem relEntropy_sub_marginalEntropy (B : Finset (Fin n)) (c : Fin s) :
    relEntropy ν μ - marginalEntropy c ν μ B = ∑ τ, classMass B c ν τ *
      relEntropy (condLaw ν (fibre k B τ)) (condLaw μ (fibre k B τ)) := by
  have hνc : ∀ σ, ν σ ≠ 0 → σ ∈ colourings k := fun σ h => hμc σ fun h' => h (hνμ σ h')
  have key : ∀ τ, classMass B c ν τ *
      relEntropy (condLaw ν (fibre k B τ)) (condLaw μ (fibre k B τ)) =
      ∑ σ, (if restrictCompl B c σ = τ then ν σ * (log (ν σ / μ σ) -
        log (classMass B c ν τ / classMass B c μ τ)) else 0) := by
    intro τ
    by_cases hrec : ∃ σ₀, restrictCompl B c σ₀ = τ
    · obtain ⟨σ₀, rfl⟩ := hrec
      unfold relEntropy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hν' := classMass_mul_condLaw hν0 hνc B c σ₀ σ
      have hμ' := classMass_mul_condLaw hμ0 hμc B c σ₀ σ
      by_cases hr : restrictCompl B c σ = restrictCompl B c σ₀
      · rw [ite_eq_left hr] at hν' hμ' ⊢
        by_cases hνσ : ν σ = 0
        · rw [hνσ, zero_mul, ← mul_assoc, hν', hνσ, zero_mul]
        · have hνpos : 0 < ν σ := lt_of_le_of_ne (hν0 σ) (Ne.symm hνσ)
          have hμpos : 0 < μ σ := lt_of_le_of_ne (hμ0 σ) fun h => hνσ (hνμ σ h.symm)
          have hcν : 0 < classMass B c ν (restrictCompl B c σ₀) :=
            lt_of_lt_of_le hνpos (hr ▸ le_classMass hν0 σ)
          have hcμ : 0 < classMass B c μ (restrictCompl B c σ₀) :=
            lt_of_lt_of_le hμpos (hr ▸ le_classMass hμ0 σ)
          have e1 : condLaw ν (fibre k B (restrictCompl B c σ₀)) σ =
              ν σ / classMass B c ν (restrictCompl B c σ₀) := by
            rw [eq_div_iff hcν.ne', mul_comm]
            exact hν'
          have e2 : condLaw μ (fibre k B (restrictCompl B c σ₀)) σ =
              μ σ / classMass B c μ (restrictCompl B c σ₀) := by
            rw [eq_div_iff hcμ.ne', mul_comm]
            exact hμ'
          rw [e1, e2, log_ratio_sub_log_ratio hνpos hcν hμpos hcμ]
          have := hcν.ne'
          field_simp
      · rw [ite_eq_right hr] at hν' ⊢
        rw [← mul_assoc, hν', zero_mul]
    · rw [classMass_eq_zero_of_not_exists hrec, zero_mul]
      exact (Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => hrec ⟨σ, h⟩).symm
  rw [Finset.sum_congr rfl fun τ _ => key τ, Finset.sum_comm]
  unfold relEntropy marginalEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), mul_sub]

theorem marginalEntropy_erase_sub_eq_sum {B : Finset (Fin n)} {x : Fin n} (hx : x ∈ B) (c : Fin s) :
    marginalEntropy c ν μ (B.erase x) - marginalEntropy c ν μ B = ∑ τ, classMass B c ν τ *
      relEntropy (siteMarginal (condLaw ν (fibre k B τ)) x)
        (siteMarginal (condLaw μ (fibre k B τ)) x) := by
  have hνc : ∀ σ, ν σ ≠ 0 → σ ∈ colourings k := fun σ h => hμc σ fun h' => h (hνμ σ h')
  obtain ⟨L, hL⟩ : ∃ L : (Fin n → Fin s) × Fin s → ℝ, L = fun p =>
      log (siteMarginal (condLaw ν (fibre k B p.1)) x p.2 /
        siteMarginal (condLaw μ (fibre k B p.1)) x p.2) := ⟨_, rfl⟩
  have h1 : marginalEntropy c ν μ (B.erase x) - marginalEntropy c ν μ B =
      ∑ σ, ν σ * L (restrictCompl B c σ, σ x) := by
    unfold marginalEntropy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_sub, classMass_restrictCompl_erase hx, classMass_restrictCompl_erase hx]
    by_cases hνσ : ν σ = 0
    · rw [hνσ, zero_mul, zero_mul]
    have hνpos : 0 < ν σ := lt_of_le_of_ne (hν0 σ) (Ne.symm hνσ)
    have hμpos : 0 < μ σ := lt_of_le_of_ne (hμ0 σ) fun h => hνσ (hνμ σ h.symm)
    have hsν := lt_of_lt_of_le hνpos (le_siteClassMass hν0 x σ (B := B) (c := c))
    have hsμ := lt_of_lt_of_le hμpos (le_siteClassMass hμ0 x σ (B := B) (c := c))
    have hcν := lt_of_lt_of_le hνpos (le_classMass hν0 σ (B := B) (c := c))
    have hcμ := lt_of_lt_of_le hμpos (le_classMass hμ0 σ (B := B) (c := c))
    have e1 := classMass_mul_siteMarginal hν0 hνc B c x (restrictCompl B c σ) (σ x)
    have e2 := classMass_mul_siteMarginal hμ0 hμc B c x (restrictCompl B c σ) (σ x)
    have f1 : siteMarginal (condLaw ν (fibre k B (restrictCompl B c σ))) x (σ x) =
        siteClassMass B c ν x (restrictCompl B c σ, σ x) /
          classMass B c ν (restrictCompl B c σ) := by
      rw [eq_div_iff hcν.ne', mul_comm]
      exact e1
    have f2 : siteMarginal (condLaw μ (fibre k B (restrictCompl B c σ))) x (σ x) =
        siteClassMass B c μ x (restrictCompl B c σ, σ x) /
          classMass B c μ (restrictCompl B c σ) := by
      rw [eq_div_iff hcμ.ne', mul_comm]
      exact e2
    simp only [hL]
    rw [f1, f2, log_ratio_sub_log_ratio hsν hcν hsμ hcμ]
  rw [h1, ← sum_siteClassMass_mul B c ν x L, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold relEntropy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← classMass_mul_siteMarginal hν0 hνc B c x τ a, mul_assoc, hL]

omit hμc in
theorem marginalEntropy_nonneg (hν1 : ∑ σ, ν σ = 1) (hμ1 : ∑ σ, μ σ = 1) (B : Finset (Fin n))
    (c : Fin s) : 0 ≤ marginalEntropy c ν μ B := by
  unfold marginalEntropy
  rw [sum_mul_restrictCompl B c ν
    (fun τ => log (classMass B c ν τ / classMass B c μ τ))]
  have h : ∀ τ, classMass B c ν τ - classMass B c μ τ ≤
      classMass B c ν τ * log (classMass B c ν τ / classMass B c μ τ) := fun τ =>
    sub_le_mul_log_div (classMass_nonneg hν0 τ) (classMass_nonneg hμ0 τ) fun h0 => by
      unfold classMass
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with h'
      · have hle := le_classMass hμ0 σ (B := B) (c := c)
        rw [h', h0] at hle
        exact hνμ σ (le_antisymm hle (hμ0 σ))
      · rfl
  have hs := Finset.sum_le_sum fun τ (_ : τ ∈ univ) => h τ
  rw [Finset.sum_sub_distrib, sum_classMass, sum_classMass, hν1, hμ1, sub_self] at hs
  exact hs

omit hμ0 hν0 hμc hνμ in
theorem marginalEntropy_univ (hν1 : ∑ σ, ν σ = 1) (hμ1 : ∑ σ, μ σ = 1) (c : Fin s) :
    marginalEntropy c ν μ univ = 0 := by
  unfold marginalEntropy
  simp only [classMass_univ, hν1, hμ1, div_one, Real.log_one, mul_zero, Finset.sum_const_zero]

end Laws

end

end B0167
