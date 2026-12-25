module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

namespace B0127

open scoped ComplexOrder

variable {𝔇 : Type*} [Ring 𝔇] [StarRing 𝔇] [Algebra ℂ 𝔇] [StarModule ℂ 𝔇]

structure ArchimedeanCone (C : Set 𝔇) : Prop where
  sa : ∀ c ∈ C, IsSelfAdjoint c
  zero_mem : (0 : 𝔇) ∈ C
  one_mem : (1 : 𝔇) ∈ C
  add_mem : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C
  smul_mem : ∀ r : ℝ, 0 ≤ r → ∀ a ∈ C, (r : ℂ) • a ∈ C
  arch : ∀ h : 𝔇, IsSelfAdjoint h → ∃ r : ℝ, (r : ℂ) • (1 : 𝔇) - h ∈ C
  proper : ∀ r : ℝ, (r : ℂ) • (1 : 𝔇) ∈ C → 0 ≤ r

noncomputable def hermPart (a : 𝔇) : 𝔇 := (2⁻¹ : ℂ) • (a + star a)

theorem hermPart_sa (a : 𝔇) : IsSelfAdjoint (hermPart a) := by
  show star ((2⁻¹ : ℂ) • (a + star a)) = (2⁻¹ : ℂ) • (a + star a)
  rw [star_smul, star_add, star_star, add_comm]
  congr 1
  simp

omit [StarModule ℂ 𝔇] in
theorem hermPart_add (a b : 𝔇) : hermPart (a + b) = hermPart a + hermPart b := by
  simp only [hermPart, star_add, ← smul_add]
  congr 1
  abel

omit [StarModule ℂ 𝔇] in
theorem hermPart_neg (a : 𝔇) : hermPart (-a) = -hermPart a := by
  simp only [hermPart, star_neg, ← smul_neg, neg_add]

theorem hermPart_real_smul (r : ℝ) (a : 𝔇) : hermPart ((r : ℂ) • a) = (r : ℂ) • hermPart a := by
  rw [hermPart, hermPart, star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]

omit [StarModule ℂ 𝔇] in
theorem hermPart_of_sa {a : 𝔇} (ha : IsSelfAdjoint a) : hermPart a = a := by
  rw [hermPart, ha.star_eq, ← two_smul ℂ a, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

omit [StarModule ℂ 𝔇] in
theorem hermPart_sub_star (a : 𝔇) : hermPart (a - star a) = 0 := by
  simp only [hermPart, star_sub, star_star, sub_add_sub_cancel, sub_self, smul_zero]

omit [StarModule ℂ 𝔇] in
theorem hermPart_one : hermPart (1 : 𝔇) = 1 := hermPart_of_sa (IsSelfAdjoint.one _)

def upperSet (C : Set 𝔇) (a : 𝔇) : Set ℝ := {r | (r : ℂ) • (1 : 𝔇) - hermPart a ∈ C}

noncomputable def coneBound (C : Set 𝔇) (a : 𝔇) : ℝ := sInf (upperSet C a)

namespace ArchimedeanCone

variable {C : Set 𝔇} (hC : ArchimedeanCone C)
include hC

theorem upperSet_nonempty (a : 𝔇) : (upperSet C a).Nonempty := hC.arch _ (hermPart_sa a)

omit [StarModule ℂ 𝔇] in
theorem one_smul_mem {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) • (1 : 𝔇) ∈ C :=
  hC.smul_mem r hr 1 hC.one_mem

omit [StarModule ℂ 𝔇] in
theorem upperSet_mono {a : 𝔇} {r s : ℝ} (hr : r ∈ upperSet C a) (hrs : r ≤ s) :
    s ∈ upperSet C a := by
  have h := hC.add_mem _ hr _ (hC.one_smul_mem (sub_nonneg.mpr hrs))
  show (s : ℂ) • (1 : 𝔇) - hermPart a ∈ C
  convert h using 1
  rw [Complex.ofReal_sub, sub_smul]
  abel

omit [StarModule ℂ 𝔇] in
theorem add_mem_upperSet {a b : 𝔇} {r s : ℝ} (hr : r ∈ upperSet C a) (hs : s ∈ upperSet C b) :
    r + s ∈ upperSet C (a + b) := by
  have h := hC.add_mem _ hr _ hs
  show ((r + s : ℝ) : ℂ) • (1 : 𝔇) - hermPart (a + b) ∈ C
  convert h using 1
  rw [hermPart_add, Complex.ofReal_add, add_smul]
  abel

theorem upperSet_bddBelow (a : 𝔇) : BddBelow (upperSet C a) := by
  obtain ⟨s, hs⟩ := hC.upperSet_nonempty (-a)
  refine ⟨-s, fun r hr => ?_⟩
  have h := hC.add_mem_upperSet hr hs
  have h0 : r + s ∈ upperSet C 0 := by simpa using h
  have h1 : ((r + s : ℝ) : ℂ) • (1 : 𝔇) ∈ C := by
    have h2 : ((r + s : ℝ) : ℂ) • (1 : 𝔇) - hermPart 0 ∈ C := h0
    rwa [show hermPart (0 : 𝔇) = 0 by simp [hermPart], sub_zero] at h2
  linarith [hC.proper _ h1]

theorem coneBound_le {a : 𝔇} {r : ℝ} (hr : r ∈ upperSet C a) : coneBound C a ≤ r :=
  csInf_le (hC.upperSet_bddBelow a) hr

theorem le_coneBound {a : 𝔇} {t : ℝ} (h : ∀ r ∈ upperSet C a, t ≤ r) : t ≤ coneBound C a :=
  le_csInf (hC.upperSet_nonempty a) h

theorem coneBound_add (a b : 𝔇) : coneBound C (a + b) ≤ coneBound C a + coneBound C b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr, hr'⟩ := exists_lt_of_csInf_lt (hC.upperSet_nonempty a)
    (show coneBound C a < coneBound C a + ε / 2 by linarith)
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt (hC.upperSet_nonempty b)
    (show coneBound C b < coneBound C b + ε / 2 by linarith)
  have h := hC.coneBound_le (hC.add_mem_upperSet hr hs)
  linarith

theorem smul_mem_upperSet {a : 𝔇} {r c : ℝ} (hc : 0 ≤ c) (hr : r ∈ upperSet C a) :
    c * r ∈ upperSet C ((c : ℂ) • a) := by
  have h := hC.smul_mem c hc _ hr
  show ((c * r : ℝ) : ℂ) • (1 : 𝔇) - hermPart ((c : ℂ) • a) ∈ C
  convert h using 1
  rw [hermPart_real_smul, smul_sub, smul_smul, Complex.ofReal_mul]

theorem coneBound_smul {c : ℝ} (hc : 0 < c) (a : 𝔇) :
    coneBound C ((c : ℂ) • a) = c * coneBound C a := by
  refine le_antisymm ?_ ?_
  · have h : coneBound C ((c : ℂ) • a) / c ≤ coneBound C a := by
      refine hC.le_coneBound fun r hr => ?_
      rw [div_le_iff₀ hc, mul_comm]
      exact hC.coneBound_le (hC.smul_mem_upperSet hc.le hr)
    rwa [div_le_iff₀ hc, mul_comm] at h
  · refine hC.le_coneBound fun r hr => ?_
    have h := hC.smul_mem_upperSet (inv_nonneg.mpr hc.le) hr
    rw [Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),
      one_smul] at h
    have h2 := hC.coneBound_le h
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at h2
    exact h2

theorem coneBound_zero : coneBound C (0 : 𝔇) = 0 := by
  have h0 : hermPart (0 : 𝔇) = 0 := by simp [hermPart]
  refine le_antisymm (hC.coneBound_le ?_) (hC.le_coneBound fun r hr => ?_)
  · show ((0 : ℝ) : ℂ) • (1 : 𝔇) - hermPart 0 ∈ C
    rw [h0, Complex.ofReal_zero, zero_smul, sub_zero]
    exact hC.zero_mem
  · have h : (r : ℂ) • (1 : 𝔇) - hermPart 0 ∈ C := hr
    rw [h0, sub_zero] at h
    exact hC.proper r h

omit [StarModule ℂ 𝔇] hC in
theorem coneBound_eq_of_hermPart_eq {a b : 𝔇} (h : hermPart a = hermPart b) :
    coneBound C a = coneBound C b := by
  simp only [coneBound, upperSet, h]

theorem coneBound_neg_le {c : 𝔇} (hc : c ∈ C) : coneBound C (-c) ≤ 0 := by
  refine hC.coneBound_le ?_
  show ((0 : ℝ) : ℂ) • (1 : 𝔇) - hermPart (-c) ∈ C
  rw [hermPart_neg, hermPart_of_sa (hC.sa c hc), Complex.ofReal_zero, zero_smul, zero_sub,
    neg_neg]
  exact hc

theorem coneBound_one_le : coneBound C (1 : 𝔇) ≤ 1 := by
  refine hC.coneBound_le ?_
  show ((1 : ℝ) : ℂ) • (1 : 𝔇) - hermPart 1 ∈ C
  rw [hermPart_one, Complex.ofReal_one, one_smul, sub_self]
  exact hC.zero_mem

theorem coneBound_neg_one_le : coneBound C (-1 : 𝔇) ≤ -1 := by
  refine hC.coneBound_le ?_
  show ((-1 : ℝ) : ℂ) • (1 : 𝔇) - hermPart (-1) ∈ C
  rw [hermPart_neg, hermPart_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
    sub_neg_eq_add, neg_add_cancel]
  exact hC.zero_mem

theorem coneBound_neg_nonneg {f : 𝔇} (hf : IsSelfAdjoint f) (hfC : f ∉ C) :
    0 ≤ coneBound C (-f) := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨r, hr, hr0⟩ := exists_lt_of_csInf_lt (hC.upperSet_nonempty (-f)) hlt
  have h : (r : ℂ) • (1 : 𝔇) - hermPart (-f) ∈ C := hr
  rw [hermPart_neg, hermPart_of_sa hf, sub_neg_eq_add] at h
  have h2 := hC.add_mem _ h _ (hC.one_smul_mem (neg_nonneg.mpr hr0.le))
  refine hfC ?_
  convert h2 using 1
  rw [Complex.ofReal_neg, neg_smul]
  abel

theorem coneBound_real_smul (c : ℝ) (hc : 0 < c) (a : 𝔇) :
    coneBound C (c • a) = c * coneBound C a := by
  have h : c • a = (c : ℂ) • a := (algebraMap_smul ℂ c a).symm
  rw [h, hC.coneBound_smul hc]

end ArchimedeanCone

omit [StarModule ℂ 𝔇] in
theorem hermPart_zero : hermPart (0 : 𝔇) = 0 := by simp [hermPart]

theorem ArchimedeanCone.exists_state {C : Set 𝔇} (hC : ArchimedeanCone C) {f : 𝔇}
    (hf : IsSelfAdjoint f) (hfC : f ∉ C) :
    ∃ φ : 𝔇 →ₗ[ℂ] ℂ, φ 1 = 1 ∧ (∀ c ∈ C, 0 ≤ φ c) ∧ φ f ≤ 0 ∧
      ∀ a, φ (star a) = star (φ a) := by
  have hf0 : -f ≠ 0 := fun h => hfC (by rw [neg_eq_zero.mp h]; exact hC.zero_mem)
  let ℓ : 𝔇 →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' (-f) (coneBound C (-f)) fun c hc => by
    rcases smul_eq_zero.mp hc with h | h
    · simp [h]
    · exact absurd h hf0
  have hval : ∀ (c : ℝ) (h), ℓ ⟨c • -f, h⟩ = c * coneBound C (-f) := fun c h =>
    LinearPMap.mkSpanSingleton'_apply _ _ _ c h
  have hself : ℓ ⟨-f, Submodule.mem_span_singleton_self _⟩ = coneBound C (-f) :=
    LinearPMap.mkSpanSingleton'_apply_self _ _ _ _
  have hN0 := hC.coneBound_zero
  have hℓ : ∀ x : ℓ.domain, ℓ x ≤ coneBound C x := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [hval]
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have e : c • -f = (-c) • f := by rw [smul_neg, neg_smul]
      have h2 := hC.coneBound_add (-f) f
      rw [neg_add_cancel, hN0] at h2
      show c * coneBound C (-f) ≤ coneBound C (c • -f)
      rw [e, hC.coneBound_real_smul (-c) (by linarith)]
      nlinarith
    · subst hc
      show 0 * coneBound C (-f) ≤ coneBound C ((0 : ℝ) • -f)
      rw [zero_mul, zero_smul, hN0]
    · show c * coneBound C (-f) ≤ coneBound C (c • -f)
      rw [hC.coneBound_real_smul c hc]
  obtain ⟨g, hgℓ, hgN⟩ := exists_extension_of_le_sublinear ℓ (coneBound C)
    (fun c hc x => hC.coneBound_real_smul c hc x) hC.coneBound_add hℓ
  have hgC : ∀ c ∈ C, 0 ≤ g c := fun c hc => by
    have h := (hgN (-c)).trans (hC.coneBound_neg_le hc)
    rw [map_neg] at h
    linarith
  have hg1 : g 1 = 1 := by
    have h1 := (hgN 1).trans hC.coneBound_one_le
    have h2 := (hgN (-1)).trans hC.coneBound_neg_one_le
    rw [map_neg] at h2
    linarith
  have hgf : g f ≤ 0 := by
    have h2 : g (-f) = coneBound C (-f) := (hgℓ ⟨-f, _⟩).trans hself
    rw [map_neg] at h2
    linarith [hC.coneBound_neg_nonneg hf hfC]
  have hgstar : ∀ a, g (star a) = g a := fun a => by
    have e1 : hermPart (a - star a) = hermPart 0 := by rw [hermPart_sub_star, hermPart_zero]
    have e2 : hermPart (star a - a) = hermPart 0 := by
      rw [hermPart_zero]
      simpa using hermPart_sub_star (star a)
    have h1 := hgN (a - star a)
    have h2 := hgN (star a - a)
    rw [ArchimedeanCone.coneBound_eq_of_hermPart_eq e1, hN0, map_sub] at h1
    rw [ArchimedeanCone.coneBound_eq_of_hermPart_eq e2, hN0, map_sub] at h2
    linarith
  have hgI : ∀ c : 𝔇, IsSelfAdjoint c → g (Complex.I • c) = 0 := fun c hc => by
    have h := hgstar (Complex.I • c)
    rw [star_smul, hc.star_eq, Complex.star_def, Complex.conj_I, neg_smul, map_neg] at h
    linarith
  have hφ : ∀ a, Module.Dual.extendRCLike (𝕜 := ℂ) g a =
      (g a : ℂ) - Complex.I * (g (Complex.I • a) : ℂ) :=
    fun a => Module.Dual.extendRCLike_apply g a
  refine ⟨Module.Dual.extendRCLike (𝕜 := ℂ) g, ?_, fun c hc => ?_, ?_, fun a => ?_⟩
  · rw [hφ, hg1, hgI 1 (IsSelfAdjoint.one _)]
    simp
  · rw [hφ, hgI c (hC.sa c hc), Complex.ofReal_zero, mul_zero, sub_zero]
    exact Complex.zero_le_real.mpr (hgC c hc)
  · rw [hφ, hgI f hf, Complex.ofReal_zero, mul_zero, sub_zero]
    exact_mod_cast hgf
  · have h : g (Complex.I • star a) = -g (Complex.I • a) := by
      rw [← hgstar (Complex.I • star a), star_smul, star_star, Complex.star_def, Complex.conj_I,
        neg_smul, map_neg]
    rw [hφ, hφ, hgstar, h]
    simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring

end B0127
