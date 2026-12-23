module

public import B0078.Bundles.LPair
public import B0078.Curve.FunctionZ

@[expose] public section

open Polynomial Module
open scoped nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain

def LS (S : Set Place) (D : Divisor) : Submodule ℂ K where
  carrier := {f | ∀ q ∈ S, val q f ≤ WithZero.exp (D q)}
  zero_mem' q _ := by simp
  add_mem' {f g} hf hg q hq := (Valuation.map_add _ f g).trans (max_le (hf q hq) (hg q hq))
  smul_mem' c f hf q hq := (val_smul q c f).trans (hf q hq)

lemma LS_mono (S : Set Place) {D D' : Divisor} (h : D ≤ D') : LS S D ≤ LS S D' := fun _ hf q hq =>
  (hf q hq).trans (WithZero.exp_le_exp.mpr (Finsupp.le_def.mp h q))

lemma LS_add_single_le (S : Set Place) (D : Divisor) (q : Place) :
    ∃ g ∈ LS S (D + Finsupp.single q 1),
      LS S (D + Finsupp.single q 1) ≤ LS S D ⊔ Submodule.span ℂ {g} := by
  by_cases hsub : LS S (D + Finsupp.single q 1) ≤ LS S D
  · exact ⟨0, Submodule.zero_mem _, hsub.trans le_sup_left⟩
  obtain ⟨g, hg, hgD⟩ := Set.not_subset.mp hsub
  refine ⟨g, hg, fun f hf => ?_⟩
  by_cases hfD : f ∈ LS S D
  · exact Submodule.mem_sup_left hfD
  have key : ∀ h ∈ LS S (D + Finsupp.single q 1), h ∉ LS S D →
      q ∈ S ∧ val q h = WithZero.exp (D q + 1) := by
    intro h hh hhD
    have h0 : h ≠ 0 := fun e => hhD (e ▸ Submodule.zero_mem _)
    by_contra hc
    apply hhD
    intro q' hq'
    by_cases e : q' = q
    · subst e
      have h1 := hh q' hq'
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
      rw [val_eq_exp_ord q' h0, WithZero.exp_le_exp] at h1 ⊢
      by_contra h2
      apply hc
      refine ⟨hq', ?_⟩
      rw [val_eq_exp_ord q' h0, WithZero.exp_inj]
      omega
    · have := hh q' hq'
      rwa [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne e, add_zero] at this
  obtain ⟨hqS, hvf⟩ := key f hf hfD
  obtain ⟨-, hvg⟩ := key g hg hgD
  have hg0 : g ≠ 0 := fun h => hgD (h ▸ Submodule.zero_mem _)
  have hvgne : val q g ≠ 0 := by rw [hvg]; exact WithZero.exp_ne_zero
  have hu : val q (f / g) ≤ 1 := by rw [map_div₀, hvf, hvg, div_self WithZero.exp_ne_zero]
  obtain ⟨c, hc⟩ := exists_val_sub_lt q hu
  have hmem : f - c • g ∈ LS S D := by
    intro q' hq'
    by_cases e : q' = q
    · subst e
      have hfg : f - c • g = (f / g - algebraMap ℂ K c) * g := by
        rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ f hg0]
      have hlt : val q' (f - c • g) < WithZero.exp (D q' + 1) := by
        rw [hfg, Valuation.map_mul, ← hvg]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hvgne) hc
      exact le_exp_of_lt_exp_add_one hlt
    · have h1 := hf q' hq'
      have h2 := hg q' hq'
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne e, add_zero] at h1 h2
      exact (Valuation.map_sub _ _ _).trans (max_le h1 ((val_smul q' c g).trans h2))
  have : f = (f - c • g) + c • g := by abel
  rw [this]
  exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self g))

lemma quot_LS_add_single (S : Set Place) (D : Divisor) (q : Place) :
    FiniteDimensional ℂ (LPair.quot (LS S (D + Finsupp.single q 1)) (LS S D)) ∧
      finrank ℂ (LPair.quot (LS S (D + Finsupp.single q 1)) (LS S D)) ≤ 1 := by
  obtain ⟨g, hg, hle⟩ := LS_add_single_le S D q
  set B := LS S (D + Finsupp.single q 1)
  set A := LS S D
  let φ : ℂ →ₗ[ℂ] LPair.quot B A :=
    (A.comap B.subtype).mkQ ∘ₗ (LinearMap.toSpanSingleton ℂ B ⟨g, hg⟩)
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, ha, w, hw, hb⟩ := Submodule.mem_sup.mp (hle b.2)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨c, ?_⟩
    change Submodule.Quotient.mk (c • (⟨g, hg⟩ : B)) = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq]
    change ((c • (⟨g, hg⟩ : B) - b : B) : K) ∈ A
    simp only [Submodule.coe_sub, Submodule.coe_smul]
    rw [← hb]
    simpa using Submodule.neg_mem _ ha
  have hfin : FiniteDimensional ℂ (LPair.quot B A) :=
    Module.Finite.of_surjective φ hφ
  refine ⟨hfin, ?_⟩
  calc finrank ℂ (LPair.quot B A) = finrank ℂ (LinearMap.range φ) := by
        rw [LinearMap.range_eq_top.mpr hφ, finrank_top]
    _ ≤ finrank ℂ ℂ := LinearMap.finrank_range_le φ
    _ = 1 := finrank_self ℂ

abbrev Paff (D : Divisor) : Submodule ℂ K := LS {q | q ≠ none} D

abbrev Λinf (D : Divisor) : Submodule ℂ K := LS {none} D

lemma Paff_inf_Λinf (D : Divisor) : Paff D ⊓ Λinf D = L D := by
  ext f
  simp only [Submodule.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩ q
    by_cases hq : q = none
    · exact h2 q hq
    · exact h1 q hq
  · intro h
    exact ⟨fun q _ => h q, fun q _ => h q⟩

lemma exists_R_add (f : K) : ∃ r : R, vInf (f - algebraMap R K r) ≤ WithZero.exp 1 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  set c := nrm b with hc_def
  have hc : c ≠ 0 := nrm_ne_zero hb0
  obtain ⟨p, q, hpq⟩ := eq_smul_basis (a * conj b)
  have hcR : algebraMap ℂ[X] R c ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℂ[X] R)).mpr hc
  have hcK : algebraMap R K (algebraMap ℂ[X] R c) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hcR
  have hcgK : algebraMap R K (conj b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      ((map_ne_zero_iff _ conj.injective).mpr hb0)
  have hfrac : algebraMap R K a / algebraMap R K b =
      algebraMap R K (p • 1 + q • yc) / algebraMap R K (algebraMap ℂ[X] R c) := by
    rw [hpq, ← mul_conj, map_mul, map_mul, mul_div_mul_right _ _ hcgK]
  refine ⟨(p / c) • 1 + (q / c) • yc, ?_⟩
  have hrem : p • (1 : R) + q • yc - algebraMap ℂ[X] R c * ((p / c) • 1 + (q / c) • yc) =
      (p % c) • 1 + (q % c) • yc := by
    have e1 := congrArg (algebraMap ℂ[X] R) (EuclideanDomain.div_add_mod p c)
    have e2 := congrArg (algebraMap ℂ[X] R) (EuclideanDomain.div_add_mod q c)
    rw [map_add, map_mul] at e1 e2
    simp only [Algebra.smul_def, mul_one]
    linear_combination -e1 - yc * e2
  rw [hfrac, show algebraMap R K (p • 1 + q • yc) / algebraMap R K (algebraMap ℂ[X] R c) -
      algebraMap R K ((p / c) • 1 + (q / c) • yc) =
      algebraMap R K ((p % c) • 1 + (q % c) • yc) / algebraMap R K (algebraMap ℂ[X] R c) by
    rw [← hrem, map_sub, map_mul]; field_simp]
  rw [map_div₀, vInf_algebraMap, vInf_algebraMap, vR_apply hcR]
  have hdc : degN (algebraMap ℂ[X] R c) = 2 * c.natDegree := by
    have : algebraMap ℂ[X] R c = c • (1 : R) + (0 : ℂ[X]) • yc := by
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
    rw [degN, this, nrm_smul_basis, zero_pow two_ne_zero, zero_mul, sub_zero, natDegree_pow]
  rw [div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero), hdc, ← WithZero.exp_add]
  by_cases hr : (p % c) • (1 : R) + (q % c) • yc = 0
  · rw [hr, Valuation.map_zero]; exact zero_le
  rw [vR_apply hr, WithZero.exp_le_exp]
  have hle : degN ((p % c) • (1 : R) + (q % c) • yc) ≤ 2 * c.natDegree + 1 := by
    rw [degN_le_iff, mem_degreeLT, mem_degreeLT]
    have h1 := Polynomial.degree_mod_lt p hc
    have h2 := Polynomial.degree_mod_lt q hc
    rw [degree_eq_natDegree hc] at h1 h2
    have hn1 : c.natDegree ≤ (2 * c.natDegree + 1) / 2 + 1 := by omega
    have hn2 : c.natDegree ≤ (2 * c.natDegree + 1 - 1) / 2 := by omega
    constructor
    · refine h1.trans_le ?_
      rw [Nat.cast_withBot, Nat.cast_withBot]
      exact WithBot.coe_le_coe.mpr hn1
    · refine h2.trans_le ?_
      rw [Nat.cast_withBot, Nat.cast_withBot]
      exact WithBot.coe_le_coe.mpr hn2
  push_cast
  omega

lemma Paff_sup_Λinf_eq_top {D : Divisor} (hD : oD ≤ D) : Paff D ⊔ Λinf D = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨r, hr⟩ := exists_R_add f
  have hrP : algebraMap R K r ∈ Paff D := by
    intro q hq
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hq
    have h0 := Finsupp.le_def.mp hD (some v)
    simp only [oD, Finsupp.single_eq_of_ne (Option.some_ne_none v)] at h0
    exact (val_some_algebraMap_le_one v r).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact h0)
  have hgΛ : f - algebraMap R K r ∈ Λinf D := by
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    have h0 := Finsupp.le_def.mp hD none
    simp only [oD, Finsupp.single_eq_same] at h0
    exact hr.trans (WithZero.exp_le_exp.mpr h0)
  have : f = algebraMap R K r + (f - algebraMap R K r) := by abel
  rw [this]
  exact Submodule.add_mem_sup hrP hgΛ

lemma finiteDimensional_quotient_iff {A : Submodule ℂ K} :
    FiniteDimensional ℂ (K ⧸ A) ↔ ∃ F : Submodule ℂ K, FiniteDimensional ℂ F ∧ F ⊔ A = ⊤ := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := Submodule.exists_isCompl A
    refine ⟨F, LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl A F hF), ?_⟩
    rw [sup_comm]; exact hF.sup_eq_top
  · rintro ⟨F, hF, htop⟩
    refine Module.Finite.of_surjective (A.mkQ ∘ₗ F.subtype) fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hy : y ∈ F ⊔ A := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨⟨u, hu⟩, ?_⟩
    change Submodule.Quotient.mk u = Submodule.Quotient.mk (u + w)
    rw [Submodule.Quotient.eq]
    simpa using Submodule.neg_mem _ hw

lemma H1_step (D : Divisor) (q : Place)
    (h : ∃ F : Submodule ℂ K, FiniteDimensional ℂ F ∧
      F ⊔ (Paff (D + Finsupp.single q 1) ⊔ Λinf (D + Finsupp.single q 1)) = ⊤) :
    ∃ F : Submodule ℂ K, FiniteDimensional ℂ F ∧ F ⊔ (Paff D ⊔ Λinf D) = ⊤ := by
  obtain ⟨F, hF, htop⟩ := h
  obtain ⟨g₁, -, h₁⟩ := LS_add_single_le {q | q ≠ none} D q
  obtain ⟨g₂, -, h₂⟩ := LS_add_single_le {none} D q
  refine ⟨F ⊔ Submodule.span ℂ {g₁} ⊔ Submodule.span ℂ {g₂}, inferInstance, ?_⟩
  rw [eq_top_iff, ← htop]
  refine sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) (sup_le ?_ ?_)
  · refine h₁.trans (sup_le (le_sup_left.trans le_sup_right) ?_)
    exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  · refine h₂.trans (sup_le (le_sup_right.trans le_sup_right) ?_)
    exact le_sup_right.trans le_sup_left

theorem finiteDimensional_H1 (D : Divisor) : FiniteDimensional ℂ (K ⧸ (Paff D ⊔ Λinf D)) := by
  rw [finiteDimensional_quotient_iff]
  set D' : Divisor := D ⊔ oD
  have hD' : ∃ F : Submodule ℂ K, FiniteDimensional ℂ F ∧ F ⊔ (Paff D' ⊔ Λinf D') = ⊤ :=
    ⟨⊥, inferInstance, by rw [bot_sup_eq]; exact Paff_sup_Λinf_eq_top le_sup_right⟩
  suffices key : ∀ n : ℕ, ∀ D₁ : Divisor, D₁ ≤ D' → deg (D' - D₁) = n →
      ∃ F : Submodule ℂ K, FiniteDimensional ℂ F ∧ F ⊔ (Paff D₁ ⊔ Λinf D₁) = ⊤ by
    have hle : D ≤ D' := le_sup_left
    have hnn : 0 ≤ D' - D := by
      rw [Finsupp.le_def]; intro q
      have := Finsupp.le_def.mp hle q
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
    exact key _ D hle (Int.toNat_of_nonneg (deg_nonneg hnn)).symm
  intro n
  induction n with
  | zero =>
    intro D₁ h1 h2
    have hnn : 0 ≤ D' - D₁ := by
      rw [Finsupp.le_def]; intro q
      have := Finsupp.le_def.mp h1 q
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
    have h0 := eq_zero_of_nonneg_of_deg_eq_zero hnn (by exact_mod_cast h2)
    rw [sub_eq_zero] at h0
    rw [← h0]; exact hD'
  | succ n ih =>
    intro D₁ h1 h2
    have hnn : 0 ≤ D' - D₁ := by
      rw [Finsupp.le_def]; intro q
      have := Finsupp.le_def.mp h1 q
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
    obtain ⟨q, hq⟩ := exists_pos_of_nonneg_of_deg_pos hnn (by rw [h2]; positivity)
    apply H1_step D₁ q
    apply ih
    · rw [Finsupp.le_def]; intro q'
      have := Finsupp.le_def.mp h1 q'
      by_cases e : q' = q
      · subst e
        simp only [Finsupp.coe_sub, Pi.sub_apply] at hq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne e, add_zero]
        exact this
    · rw [show D' - (D₁ + Finsupp.single q 1) = (D' - D₁) - Finsupp.single q 1 by abel,
        map_sub, h2, deg_single]
      push_cast; ring

def lineLP (D : Divisor) : LPair K where
  P := Paff D
  Λ := Λinf D
  fin₀ := by rw [Paff_inf_Λinf]; infer_instance
  fin₁ := finiteDimensional_H1 D

end Curve

end

end B0078
