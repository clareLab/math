module

public import B0198.Arithmetic.DefectNorm
public import B0198.Arithmetic.InfiniteNorm

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped WithZero Classical

section

variable {k : Type*} [NormedField k] [CharZero k] [IsUltrametricDist k] [ProperSpace k]

omit [IsUltrametricDist k] [ProperSpace k] [CharZero k] in
theorem quadraticNorm_left_square_mul (a b z : k) (h : quadraticNorm (z ^ 2 * a) b) :
    quadraticNorm a b := by
  obtain ⟨x, y, he⟩ := h
  exact ⟨x, z * y, by rw [he]; ring⟩

theorem unit_nonNorm (a : k) (ha : ‖a‖ = 1) (hn : ¬ IsSquare a)
    (b : k) (hb : ∀ z : k, ‖b‖ ≠ ‖z‖ ^ 2) (c : k) (hc : ‖c‖ = 1)
    (hp : ∀ t : k, ‖t‖ ≤ 1 → 1 ≤ ‖t ^ 2 + t - c‖)
    (hr : ‖(2 : k)‖ < 1 → ∀ u : k, ‖u‖ ≤ 1 → ∃ t : k, ‖t‖ ≤ 1 ∧ ‖u - t ^ 2‖ < 1) :
    ∃ r : k, ¬ quadraticNorm a r := by
  obtain ⟨x, d, _, he, hl, hu, hm⟩ := exists_quadratic_defect a ha hn
  rw [he]
  suffices ∃ r : k, ¬ quadraticNorm (1 + d) r by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, fun h => hr (quadraticNorm_left_square_mul _ _ x h)⟩
  rcases hu.eq_or_lt with h | h
  · have h₀ : (2 : k) ^ 2 ≠ 0 := by norm_num
    have hc' : ‖d / 2 ^ 2‖ ≤ 1 := by
      rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr h₀)]
    have hh := nonNorm_of_odd _ hc' (defect_polynomial d h.symm hm) hb
    rw [mul_div_cancel₀ _ h₀] at hh
    exact ⟨b, hh⟩
  · have ht : ‖(2 : k)‖ < 1 := by
      rw [norm_pow] at h
      nlinarith
    exact ⟨_, nonNorm_ramified d h hl (defect_not_square_norm d h hm (hr ht)) c hc.le hp⟩

theorem exists_nonNorm (a : k) (hn : ¬ IsSquare a)
    (b : k) (hb : ∀ z : k, ‖b‖ ≠ ‖z‖ ^ 2) (c : k) (hc : ‖c‖ = 1)
    (hp : ∀ t : k, ‖t‖ ≤ 1 → 1 ≤ ‖t ^ 2 + t - c‖)
    (hr : ‖(2 : k)‖ < 1 → ∀ u : k, ‖u‖ ≤ 1 → ∃ t : k, ‖t‖ ≤ 1 ∧ ‖u - t ^ 2‖ < 1) :
    ∃ r : k, ¬ quadraticNorm a r := by
  by_cases h : ∀ z : k, ‖a‖ ≠ ‖z‖ ^ 2
  · have h0 : 1 + 2 ^ 2 * c ≠ 0 := by
      intro he
      have e := norm_quadraticForm c hc.le hp 0 1
      rw [he] at e
      have ht : 0 < max ‖(0 : k) - 1‖ ‖2 * (1 : k)‖ := by simp
      exact (pow_pos ht 2).ne (by simpa using e)
    exact ⟨_, fun he => nonNorm_of_odd c hc.le hp h (quadraticNorm_symm h0 he)⟩
  push Not at h
  obtain ⟨z, hz⟩ := h
  have ha : a ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
  have hz0 : z ≠ 0 := fun h => ha (norm_eq_zero.mp (by simp [hz, h]))
  let u := a / z ^ 2
  have he : z ^ 2 * u = a := by unfold u; field_simp
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, norm_pow, ← hz, div_self (norm_ne_zero_iff.mpr ha)]
  have hs : ¬ IsSquare u := by
    rintro ⟨x, hx⟩
    exact hn ⟨z * x, by rw [← he, hx]; ring⟩
  obtain ⟨r, h⟩ := unit_nonNorm u hu hs b hb c hc hp hr
  exact ⟨r, fun e => h (quadraticNorm_left_square_mul u r z (he.symm ▸ e))⟩

end

variable {K : Type*} [Field K] [NumberField K]

theorem finite_nonNorm (a : Kˣ) (p : PrimeIdeal K) (hn : nonsplit a (.inl p)) :
    ∃ b : Kˣ, ¬ localNorm a b (.inl p) := by
  have := charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
  let := properSpace_adicCompletion p
  obtain ⟨b, hb⟩ := odd_valuation_exists p
  have hh (z : p.adicCompletion K) : ‖(localUnit p b).val‖ ≠ ‖z‖ ^ 2 := by
    intro e
    rw [← norm_pow] at e
    apply hb
    apply (even_ord_iff p b).mpr
    exact ⟨z, le_antisymm (Valued.toNormedField.norm_le_iff.mp e.le)
      (Valued.toNormedField.norm_le_iff.mp e.ge)⟩
  obtain ⟨c, hc, hp⟩ := missing_residue p
  obtain ⟨r, hr⟩ := exists_nonNorm (localUnit p a).val hn _ hh c hc hp
    (residue_square_approximation p)
  have hr0 : r ≠ 0 := fun e => hr ⟨0, 0, by simp [e]⟩
  let S : Finset (PrimeIdeal K) := {p}
  let ξ : LocalClasses S :=
    ⟨fun q => if h : q.val = p then h.symm ▸
      (QuotientGroup.mk (Units.mk0 r hr0) : SquareClass (p.adicCompletion K)) else 1, 1⟩
  obtain ⟨x, hx⟩ := localSquareClasses_surjective S ξ
  refine ⟨x, fun h => hr ?_⟩
  have e := congrFun (congrArg Prod.fst hx) ⟨p, Finset.mem_singleton_self p⟩
  change localClass (p.adicCompletion K) (QuotientGroup.mk x) =
    ξ.1 ⟨p, Finset.mem_singleton_self p⟩ at e
  rw [localClass_mk] at e
  simp only [ξ] at e
  obtain ⟨z, hz⟩ := (squareClass_eq _ _).mp e
  have he := congrArg Units.val hz
  rw [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val] at he
  rw [he]
  exact quadraticNorm_mul h (quadraticNorm_of_square _ _)

end B0198.Arithmetic
