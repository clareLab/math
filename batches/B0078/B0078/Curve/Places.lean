module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.TotallySplit
public import B0078.Curve.Ring

@[expose] public section

open Polynomial Module
open scoped Polynomial.Bivariate nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain

lemma exists_sub_smul_mem {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {A B : Submodule k V} [FiniteDimensional k B] (hAB : A ≤ B)
    (hdim : finrank k B ≤ finrank k A + 1) {f g : V} (hf : f ∈ B) (hg : g ∈ B) (hgA : g ∉ A) :
    ∃ c : k, f - c • g ∈ A := by
  have : FiniteDimensional k A := Submodule.finiteDimensional_of_le hAB
  have hspan : Submodule.span k {g} ≤ B := (Submodule.span_singleton_le_iff_mem g B).mpr hg
  have hinf : A ⊓ Submodule.span k {g} = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨hzA, hzg⟩ := Submodule.mem_inf.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzg
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using A.smul_mem c⁻¹ hzA) hgA
  have hg0 : g ≠ 0 := fun h => hgA (h ▸ A.zero_mem)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span k {g})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hg0] at hsum
  have hle : A ⊔ Submodule.span k {g} ≤ B := sup_le hAB hspan
  have heq : A ⊔ Submodule.span k {g} = B :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hsum]; exact hdim)
  rw [← heq] at hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨c, by simpa using ha⟩

def degN (f : R) : ℕ := (nrm f).natDegree

private lemma wb_le {a b : ℕ} : (a : WithBot ℕ) ≤ (b : WithBot ℕ) ↔ a ≤ b := by
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_le_coe]

private lemma wb_lt {a b : ℕ} : (a : WithBot ℕ) < (b : WithBot ℕ) ↔ a < b := by
  rw [Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]

private lemma wb_two_nsmul (d : ℕ) : 2 • (d : WithBot ℕ) = ((2 * d : ℕ) : WithBot ℕ) := by
  rw [two_nsmul, two_mul, Nat.cast_add]

private lemma wb_add_three (d : ℕ) : (d : WithBot ℕ) + 3 = ((d + 3 : ℕ) : WithBot ℕ) := by
  rw [Nat.cast_add]; rfl

lemma two_nsmul_degree_le_iff (p : ℂ[X]) (n : ℕ) :
    2 • p.degree ≤ (n : WithBot ℕ) ↔ p ∈ degreeLT ℂ (n / 2 + 1) := by
  rw [mem_degreeLT]
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [degree_zero]
    exact ⟨fun _ => WithBot.bot_lt_coe _, fun _ => by
      rw [show (2 • (⊥ : WithBot ℕ)) = ⊥ from rfl]; exact bot_le⟩
  · rw [degree_eq_natDegree hp, wb_two_nsmul, wb_le, wb_lt]
    omega

lemma two_nsmul_degree_add_three_le_iff (q : ℂ[X]) (n : ℕ) :
    2 • q.degree + 3 ≤ (n : WithBot ℕ) ↔ q ∈ degreeLT ℂ ((n - 1) / 2) := by
  rw [mem_degreeLT]
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [degree_zero]
    exact ⟨fun _ => WithBot.bot_lt_coe _, fun _ => by
      rw [show (2 • (⊥ : WithBot ℕ) + 3) = ⊥ from rfl]; exact bot_le⟩
  · rw [degree_eq_natDegree hq, wb_two_nsmul, wb_add_three, wb_le, wb_lt]
    omega

lemma degN_le_iff (p q : ℂ[X]) (n : ℕ) :
    degN (p • (1 : R) + q • yc) ≤ n ↔
      p ∈ degreeLT ℂ (n / 2 + 1) ∧ q ∈ degreeLT ℂ ((n - 1) / 2) := by
  rw [degN, natDegree_le_iff_degree_le, degree_nrm, max_le_iff,
    two_nsmul_degree_le_iff, two_nsmul_degree_add_three_le_iff]

lemma degN_zero : degN 0 = 0 := by simp [degN, nrm]

lemma degN_mul {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) : degN (f * g) = degN f + degN g := by
  rw [degN, degN, degN, nrm, map_mul, natDegree_mul (nrm_ne_zero hf) (nrm_ne_zero hg)]

def coordMap (a b : ℕ) : degreeLT ℂ a × degreeLT ℂ b →ₗ[ℂ] R where
  toFun pq := (pq.1 : ℂ[X]) • (1 : R) + (pq.2 : ℂ[X]) • yc
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add]
    rw [smul_assoc, smul_assoc]

lemma coordMap_injective (a b : ℕ) : Function.Injective (coordMap a b) := by
  intro u v h
  obtain ⟨h1, h2⟩ := smul_basis_inj h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

def Rle (n : ℕ) : Submodule ℂ R := LinearMap.range (coordMap (n / 2 + 1) ((n - 1) / 2))

lemma mem_Rle_iff (f : R) (n : ℕ) : f ∈ Rle n ↔ degN f ≤ n := by
  obtain ⟨p, q, rfl⟩ := eq_smul_basis f
  rw [degN_le_iff]
  constructor
  · rintro ⟨⟨u, v⟩, h⟩
    obtain ⟨h1, h2⟩ := smul_basis_inj h
    exact ⟨h1 ▸ u.2, h2 ▸ v.2⟩
  · rintro ⟨hp, hq⟩
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩

lemma finrank_Rle (n : ℕ) : finrank ℂ (Rle n) = n / 2 + 1 + (n - 1) / 2 := by
  rw [Rle, LinearMap.finrank_range_of_inj (coordMap_injective _ _), finrank_prod,
    (degreeLTEquiv ℂ _).finrank_eq, (degreeLTEquiv ℂ _).finrank_eq, finrank_fin_fun,
    finrank_fin_fun]

lemma finrank_Rle_of_pos {n : ℕ} (hn : 1 ≤ n) : finrank ℂ (Rle n) = n := by
  rw [finrank_Rle]; omega

lemma finrank_Rle_zero : finrank ℂ (Rle 0) = 1 := by rw [finrank_Rle]

instance (n : ℕ) : FiniteDimensional ℂ (Rle n) := by
  rw [Rle]; infer_instance

lemma Rle_mono {m n : ℕ} (h : m ≤ n) : Rle m ≤ Rle n := fun f hf => by
  rw [mem_Rle_iff] at hf ⊢; omega

lemma degN_add_le (f g : R) : degN (f + g) ≤ max (degN f) (degN g) := by
  have hf : f ∈ Rle (max (degN f) (degN g)) := (mem_Rle_iff f _).mpr (le_max_left _ _)
  have hg : g ∈ Rle (max (degN f) (degN g)) := (mem_Rle_iff g _).mpr (le_max_right _ _)
  exact (mem_Rle_iff _ _).mp (Submodule.add_mem _ hf hg)

lemma degN_algebraMap_C (c : ℂ) : degN (algebraMap ℂ R c) = 0 := by
  have h : algebraMap ℂ R c = C c • (1 : R) + (0 : ℂ[X]) • yc := by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
    exact (IsScalarTower.algebraMap_apply ℂ ℂ[X] R c)
  have := (degN_le_iff (C c) 0 0).mpr ⟨mem_degreeLT.mpr (by
    rw [Nat.zero_div, zero_add, Nat.cast_one]; exact degree_C_lt), Submodule.zero_mem _⟩
  rw [h]; omega

lemma eq_algebraMap_of_degN_le_one {f : R} (hf : degN f ≤ 1) : ∃ c : ℂ, f = algebraMap ℂ R c := by
  obtain ⟨p, q, rfl⟩ := eq_smul_basis f
  rw [degN_le_iff] at hf
  obtain ⟨hp, hq⟩ := hf
  rw [mem_degreeLT] at hp hq
  have hq0 : q = 0 := by
    simpa using hq
  have hp0 : p.degree ≤ 0 := by
    have : p.degree < 1 := by simpa using hp
    exact Nat.WithBot.lt_one_iff_le_zero.mp this
  have hpC := eq_C_of_degree_le_zero hp0
  refine ⟨p.coeff 0, ?_⟩
  rw [hq0, zero_smul, add_zero, Algebra.smul_def, mul_one]
  conv_lhs => rw [hpC]
  rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

def vR : Valuation R ℤᵐ⁰ where
  toFun f := if f = 0 then 0 else WithZero.exp ((degN f : ℕ) : ℤ)
  map_zero' := by simp
  map_one' := by
    have : degN (1 : R) = 0 := by simpa using degN_algebraMap_C 1
    simp [this]
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp [hf, hg, degN_mul hf hg, WithZero.exp_add]
  map_add_le_max' f g := by
    by_cases hfg : f + g = 0
    · simp [hfg]
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    simp only [hfg, hf, hg, ite_false, le_max_iff, WithZero.exp_le_exp, Nat.cast_le]
    rcases le_total (degN f) (degN g) with h | h
    · right; exact (degN_add_le f g).trans (max_le h le_rfl)
    · left; exact (degN_add_le f g).trans (max_le le_rfl h)

lemma vR_apply {f : R} (hf : f ≠ 0) : vR f = WithZero.exp ((degN f : ℕ) : ℤ) := by
  simp [vR, hf]

lemma vR_ne_zero {f : R} (hf : f ≠ 0) : vR f ≠ 0 := by
  rw [vR_apply hf]; exact WithZero.exp_ne_zero

lemma le_vR_supp_primeCompl : R⁰ ≤ vR.supp.primeCompl := fun f hf => by
  simp only [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
    SetLike.mem_coe, Valuation.mem_supp_iff]
  exact vR_ne_zero (nonZeroDivisors.ne_zero hf)

def vInf : Valuation K ℤᵐ⁰ := vR.extendToLocalization le_vR_supp_primeCompl K

lemma vInf_algebraMap (f : R) : vInf (algebraMap R K f) = vR f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ f

lemma vInf_algebraMap_C (c : ℂ) (hc : c ≠ 0) : vInf (algebraMap ℂ K c) = 1 := by
  rw [IsScalarTower.algebraMap_apply ℂ R K, vInf_algebraMap,
    vR_apply ((map_ne_zero_iff _ (algebraMap ℂ R).injective).mpr hc), degN_algebraMap_C]
  rfl

lemma exists_vR_sub_lt {f g : R} (hg : g ≠ 0) (hfg : vR f ≤ vR g) :
    ∃ c : ℂ, vR (f - algebraMap ℂ R c * g) < vR g := by
  by_cases hf : f = 0
  · refine ⟨0, ?_⟩
    rw [hf, map_zero, zero_mul, sub_zero, Valuation.map_zero]
    exact zero_lt_iff.mpr (vR_ne_zero hg)
  have hdeg : degN f ≤ degN g := by
    rw [vR_apply hf, vR_apply hg, WithZero.exp_le_exp, Nat.cast_le] at hfg; exact hfg
  set m := degN g
  rcases Nat.eq_zero_or_pos m with hm | hm
  · obtain ⟨a, ha⟩ := eq_algebraMap_of_degN_le_one (f := f) (by omega)
    obtain ⟨b, hb⟩ := eq_algebraMap_of_degN_le_one (f := g) (by omega)
    have hb0 : b ≠ 0 := by rintro rfl; exact hg (by simp [hb])
    refine ⟨a / b, ?_⟩
    have : f - algebraMap ℂ R (a / b) * g = 0 := by
      rw [ha, hb, ← map_mul, div_mul_cancel₀ a hb0, sub_self]
    rw [this, Valuation.map_zero]; exact zero_lt_iff.mpr (vR_ne_zero hg)
  · have hgm : g ∈ Rle m := (mem_Rle_iff g m).mpr le_rfl
    have hfm : f ∈ Rle m := (mem_Rle_iff f m).mpr hdeg
    have hgA : g ∉ Rle (m - 1) := by rw [mem_Rle_iff]; omega
    have hdim : finrank ℂ (Rle m) ≤ finrank ℂ (Rle (m - 1)) + 1 := by
      rw [finrank_Rle, finrank_Rle]; omega
    obtain ⟨c, hc⟩ := exists_sub_smul_mem (Rle_mono (Nat.sub_le m 1)) hdim hfm hgm hgA
    refine ⟨c, ?_⟩
    rw [← Algebra.smul_def]
    by_cases h0 : f - c • g = 0
    · rw [h0, Valuation.map_zero]; exact zero_lt_iff.mpr (vR_ne_zero hg)
    rw [vR_apply h0, vR_apply hg, WithZero.exp_lt_exp, Nat.cast_lt]
    have := (mem_Rle_iff _ _).mp hc
    omega

abbrev Place : Type := Option (HeightOneSpectrum R)

def val : Place → Valuation K ℤᵐ⁰
  | none => vInf
  | some v => v.valuation K

@[simp] lemma val_none : val none = vInf := rfl
@[simp] lemma val_some (v : HeightOneSpectrum R) : val (some v) = v.valuation K := rfl

lemma val_algebraMap_C (q : Place) {c : ℂ} (hc : c ≠ 0) : val q (algebraMap ℂ K c) = 1 := by
  cases q with
  | none => exact vInf_algebraMap_C c hc
  | some v =>
    rw [val_some, IsScalarTower.algebraMap_apply ℂ R K, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    have hu : IsUnit (algebraMap ℂ R c) := (Ne.isUnit hc).map _
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)

lemma val_algebraMap_C_le_one (q : Place) (c : ℂ) : val q (algebraMap ℂ K c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (val_algebraMap_C q hc).le

lemma val_smul (q : Place) (c : ℂ) (f : K) : val q (c • f) ≤ val q f := by
  rw [Algebra.smul_def, Valuation.map_mul]
  exact mul_le_of_le_one_left' (val_algebraMap_C_le_one q c)

instance : Algebra.FiniteType ℂ R := by
  unfold R; infer_instance

lemma residue_surjective (v : HeightOneSpectrum R) :
    Function.Surjective (algebraMap ℂ (R ⧸ v.asIdeal)) := by
  let := Ideal.Quotient.field v.asIdeal
  have : Algebra.FiniteType ℂ (R ⧸ v.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ v.asIdeal)
      (Ideal.Quotient.mkₐ_surjective ℂ v.asIdeal)
  have : Module.Finite ℂ (R ⧸ v.asIdeal) := finite_of_finite_type_of_isJacobsonRing ℂ _
  have : Algebra.IsIntegral ℂ (R ⧸ v.asIdeal) := Algebra.IsIntegral.of_finite ℂ _
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

lemma exists_sub_mem_asIdeal (v : HeightOneSpectrum R) (a : R) :
    ∃ c : ℂ, a - algebraMap ℂ R c ∈ v.asIdeal := by
  obtain ⟨c, hc⟩ := residue_surjective v (Ideal.Quotient.mk v.asIdeal a)
  refine ⟨c, Ideal.Quotient.eq.mp ?_⟩
  rw [← hc, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma exists_val_sub_lt (q : Place) {u : K} (hu : val q u ≤ 1) :
    ∃ c : ℂ, val q (u - algebraMap ℂ K c) < 1 := by
  cases q with
  | some v =>
    rw [val_some] at hu ⊢
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer (K := K) hu 1
    obtain ⟨c, hc⟩ := exists_sub_mem_asIdeal v a
    refine ⟨c, ?_⟩
    have h1 : v.valuation K (u - algebraMap R K a) < 1 := by
      rw [Valuation.map_sub_swap]; simpa using ha
    have h2 : v.valuation K (algebraMap R K (a - algebraMap ℂ R c)) < 1 :=
      (v.valuation_lt_one_iff_mem (K := K) _).mpr hc
    have : u - algebraMap ℂ K c = (u - algebraMap R K a) + algebraMap R K (a - algebraMap ℂ R c) :=
        by
      rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
    rw [this]; exact Valuation.map_add_lt _ h1 h2
  | none =>
    rw [val_none] at hu ⊢
    obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := R) u
    have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
    have hgK : algebraMap R K g ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hg0
    have hvg : vInf (algebraMap R K g) ≠ 0 := by rw [vInf_algebraMap]; exact vR_ne_zero hg0
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hvg), vInf_algebraMap, vInf_algebraMap] at hu
    obtain ⟨c, hc⟩ := exists_vR_sub_lt hg0 hu
    refine ⟨c, ?_⟩
    have : algebraMap R K f / algebraMap R K g - algebraMap ℂ K c =
        algebraMap R K (f - algebraMap ℂ R c * g) / algebraMap R K g := by
      rw [map_sub, map_mul, ← IsScalarTower.algebraMap_apply]; field_simp
    rw [this, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hvg), vInf_algebraMap, vInf_algebraMap]
    exact hc

lemma finite_val_ne_one {f : K} (hf : f ≠ 0) : {q : Place | val q f ≠ 1}.Finite := by
  have h1 := HeightOneSpectrum.Support.finite R f
  have h2 := HeightOneSpectrum.Support.finite R f⁻¹
  refine ((h1.union h2).image some |>.insert none).subset ?_
  rintro (_ | v) hv
  · exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, val_some] at hv
    rcases lt_or_gt_of_ne hv with h | h
    · right
      simp only [HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
      exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hf, h⟩
    · left; exact h

lemma mem_range_of_val_le_one {f : K} (h : ∀ v : HeightOneSpectrum R, val (some v) f ≤ 1) :
    ∃ r : R, algebraMap R K r = f := by
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) K f h
  exact ⟨r, hr⟩

lemma val_some_algebraMap_le_one (v : HeightOneSpectrum R) (r : R) :
    val (some v) (algebraMap R K r) ≤ 1 := v.valuation_le_one r

end Curve

end

end B0078
