module

public import B0078.Bundles.Line

@[expose] public section

open Polynomial Module
open scoped nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain

instance (S : Set Place) (D : Divisor) (q : Place) :
    FiniteDimensional ℂ (LPair.quot (LS S (D + Finsupp.single q 1)) (LS S D)) :=
  (quot_LS_add_single S D q).1

lemma finrank_quot_eq_one {S : Set Place} {D : Divisor} {q : Place} {f : K}
    (hf : f ∈ LS S (D + Finsupp.single q 1)) (hf' : f ∉ LS S D) :
    finrank ℂ (LPair.quot (LS S (D + Finsupp.single q 1)) (LS S D)) = 1 := by
  apply le_antisymm (quot_LS_add_single S D q).2
  rw [Nat.one_le_iff_ne_zero, Ne, Module.finrank_eq_zero_iff]
  intro h
  obtain ⟨c, hc0, hc⟩ := h (Submodule.Quotient.mk ⟨f, hf⟩)
  apply hf'
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc
  have := Submodule.smul_mem _ c⁻¹ hc
  simp only [Submodule.mem_comap, Submodule.subtype_apply, smul_smul,
    inv_mul_cancel₀ hc0, one_smul] at this
  exact this

lemma finrank_quot_eq_zero {S : Set Place} {D : Divisor} {q : Place} (hq : q ∉ S) :
    finrank ℂ (LPair.quot (LS S (D + Finsupp.single q 1)) (LS S D)) = 0 := by
  have heq : LS S (D + Finsupp.single q 1) = LS S D := by
    ext f
    constructor
    · intro hf q' hq'
      have := hf q' hq'
      have hne : q' ≠ q := fun e => hq (e ▸ hq')
      rwa [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hne, add_zero] at this
    · exact fun hf => LS_mono S (le_add_of_nonneg_right (single_nonneg q)) hf
  have hsub : Subsingleton (LPair.quot (LS S (D + Finsupp.single q 1)) (LS S D)) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    have : ((a - b : LS S (D + Finsupp.single q 1)) : K) ∈ LS S D := by
      rw [← heq]; exact (a - b).2
    exact this
  exact finrank_zero_of_subsingleton

lemma χ_lineLP_add_single (D : Divisor) (q : Place) :
    (lineLP (D + Finsupp.single q 1)).χ = (lineLP D).χ +
      finrank ℂ (LPair.quot (Paff (D + Finsupp.single q 1)) (Paff D)) +
      finrank ℂ (LPair.quot (Λinf (D + Finsupp.single q 1)) (Λinf D)) := by
  have h₁ : FiniteDimensional ℂ
      (LPair.quot (lineLP (D + Finsupp.single q 1)).P (lineLP D).P) :=
    (quot_LS_add_single {q | q ≠ none} D q).1
  have h₂ : FiniteDimensional ℂ
      (LPair.quot (lineLP (D + Finsupp.single q 1)).Λ (lineLP D).Λ) :=
    (quot_LS_add_single {none} D q).1
  exact LPair.χ_le (lineLP D) (lineLP (D + Finsupp.single q 1))
    (LS_mono _ (le_add_of_nonneg_right (single_nonneg q)))
    (LS_mono _ (le_add_of_nonneg_right (single_nonneg q)))

lemma degN_xc : degN xc = 2 := by simpa using degN_xc_sub 0

lemma degN_yc : degN yc = 3 := by simpa using degN_yc_add 0

lemma xc_ne_zero : xc ≠ 0 := fun h => by simpa [h, degN_zero] using degN_xc

lemma yc_ne_zero : yc ≠ 0 := fun h => by simpa [h, degN_zero] using degN_yc

lemma vInf_xK : vInf xK = WithZero.exp 2 := by
  rw [xK, vInf_algebraMap, vR_apply xc_ne_zero, degN_xc]; rfl

lemma vInf_yK : vInf yK = WithZero.exp 3 := by
  rw [yK, vInf_algebraMap, vR_apply yc_ne_zero, degN_yc]; rfl

lemma χ_step_inf (D : Divisor) {f : K} (hf : vInf f = WithZero.exp (D none + 1)) :
    (lineLP (D + oD)).χ = (lineLP D).χ + 1 := by
  have h0 : none ∉ {q : Place | q ≠ none} := by simp
  rw [χ_lineLP_add_single D none, finrank_quot_eq_zero (S := {q | q ≠ none}) (D := D) h0]
  rw [finrank_quot_eq_one (f := f) (S := {none}) (D := D) (q := none)]
  · push_cast; ring
  · intro q hq
    rw [Set.mem_singleton_iff.mp hq, val_none, hf]
    simp
  · intro h
    have := h none rfl
    rw [val_none, hf, WithZero.exp_le_exp] at this
    omega

lemma χ_step_aff (D : Divisor) (v : HeightOneSpectrum R) {f : K}
    (hf : f ∈ Paff (D + Finsupp.single (some v) 1)) (hf' : f ∉ Paff D) :
    (lineLP (D + Finsupp.single (some v) 1)).χ = (lineLP D).χ + 1 := by
  have h0 : some v ∉ ({none} : Set Place) := by simp
  rw [χ_lineLP_add_single D (some v), finrank_quot_eq_one hf hf',
    finrank_quot_eq_zero (S := {none}) (D := D) h0]
  push_cast; ring

lemma χ_three_o : (lineLP (3 • oD)).χ = (lineLP 0).χ + 3 := by
  have h1 : (lineLP (0 + oD)).χ = (lineLP 0).χ + 1 := by
    apply χ_step_inf 0 (f := yK / xK)
    rw [map_div₀, vInf_xK, vInf_yK, ← WithZero.exp_sub]; norm_num
  have h2 : (lineLP (oD + oD)).χ = (lineLP oD).χ + 1 := by
    apply χ_step_inf oD (f := xK)
    rw [vInf_xK]; simp [oD]
  have h3 : (lineLP (2 • oD + oD)).χ = (lineLP (2 • oD)).χ + 1 := by
    apply χ_step_inf (2 • oD) (f := yK)
    rw [vInf_yK]; simp [oD]
  rw [zero_add] at h1
  rw [show oD + oD = 2 • oD by rw [two_nsmul]] at h2
  rw [show 2 • oD + oD = 3 • oD by abel] at h3
  rw [h3, h2, h1]; ring

lemma χ_minus (v : HeightOneSpectrum R) :
    (lineLP 0).χ = (lineLP (-(2 • oD) - Finsupp.single (some v) 1)).χ + 3 := by
  set D₀ : Divisor := -(2 • oD) - Finsupp.single (some v) 1
  have h1 : (lineLP (D₀ + Finsupp.single (some v) 1)).χ = (lineLP D₀).χ + 1 := by
    apply χ_step_aff D₀ v (f := 1)
    · intro q hq
      rw [Valuation.map_one]
      obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp hq
      simp only [D₀, oD, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        Finsupp.single_eq_of_ne (Option.some_ne_none w), smul_zero, neg_zero, zero_sub]
      simp
    · intro h
      have := h (some v) (by simp)
      rw [Valuation.map_one] at this
      simp only [D₀, oD, Finsupp.coe_sub, Finsupp.coe_neg, Finsupp.coe_smul, Pi.sub_apply,
        Pi.neg_apply, Pi.smul_apply, Finsupp.single_eq_of_ne (Option.some_ne_none v),
        smul_zero, neg_zero, zero_sub, Finsupp.single_eq_same] at this
      exact absurd this (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
  have e1 : D₀ + Finsupp.single (some v) 1 = -(2 • oD) := by simp [D₀]
  rw [e1] at h1
  have h2 : (lineLP (-(2 • oD) + oD)).χ = (lineLP (-(2 • oD))).χ + 1 := by
    apply χ_step_inf (-(2 • oD)) (f := xK / yK)
    rw [map_div₀, vInf_xK, vInf_yK, ← WithZero.exp_sub]; simp [oD]
  have h3 : (lineLP (-oD + oD)).χ = (lineLP (-oD)).χ + 1 := by
    apply χ_step_inf (-oD) (f := 1)
    rw [Valuation.map_one]; simp [oD]
  rw [show -(2 • oD) + oD = -oD by rw [two_nsmul]; abel] at h2
  rw [neg_add_cancel] at h3
  rw [h3, h2, h1]; ring

theorem χ_divN₁_add_χ_divN₂ (v : HeightOneSpectrum R) :
    (lineLP (-(2 • oD) - Finsupp.single (some v) 1)).χ + (lineLP (3 • oD)).χ =
      2 * (lineLP 0).χ := by
  have := χ_minus v
  rw [χ_three_o]
  linarith

end Curve

end

end B0078
