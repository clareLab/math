module

public import Mathlib.RingTheory.LocalProperties.Reduced
public import B0078.Bundles.PhiLP
public import B0078.Modules.HomOrder

@[expose] public section

open Module Function
open scoped WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod

lemma val_le_of_mul {q : Place} {f u : K} {a b : ℤ} (hf : val q f = WithZero.exp a)
    (h : val q (f * u) ≤ WithZero.exp b) : val q u ≤ WithZero.exp (b - a) := by
  rw [Valuation.map_mul, hf] at h
  rw [WithZero.exp_sub, le_div_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero), mul_comm]
  exact h

lemma eq_zero_of_val_le (q : Place) {x : K} (B : ℤ)
    (h : ∀ n : ℕ, val q x ≤ WithZero.exp (B - n)) : x = 0 := by
  by_contra hx
  have h1 := h (B + ord q x + 1).toNat
  rw [val_eq_exp_ord q hx, WithZero.exp_le_exp] at h1
  omega

lemma le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ WithZero.exp (-1) := by
  apply le_exp_of_lt_exp_add_one
  simpa using h

lemma exists_exact_val {E : Divisor} (hE : 2 ≤ deg E) (q : Place) :
    ∃ f ∈ L E, val q f = WithZero.exp (E q) := by
  obtain ⟨f, hf, hf'⟩ := IsConcreteLE.exists_of_lt (L_sub_single_lt hE q)
  exact ⟨f, hf, val_eq_of_not_mem hf hf'⟩

lemma yK_sub_five : yK - 5 = algebraMap R K (yc - algebraMap ℂ R 5) := by
  rw [map_sub, algK_C, map_ofNat]

lemma degN_yc_sub_five : degN (yc - algebraMap ℂ R 5) = 3 := by
  have : yc - algebraMap ℂ R 5 = yc + algebraMap ℂ R (-5) := by rw [map_neg]; ring
  rw [this]; exact degN_yc_add (-5)

lemma vInf_yK_sub_five : vInf (yK - 5) = WithZero.exp 3 := by
  rw [yK_sub_five, vInf_algebraMap, vR_apply (yc_sub_ne_zero 5), degN_yc_sub_five]; rfl

lemma vInf_xK_sub_three : vInf (xK - 3) = WithZero.exp 2 := by
  rw [xK_sub_three, vInf_algebraMap, vR_apply (xc_sub_ne_zero 3), degN_xc_sub]; rfl

lemma val_vp_yK_sub_five_lt : val (some vp) (yK - 5) < 1 := by
  rw [yK_sub_five, val_some]
  exact (vp.valuation_lt_one_iff_mem (K := K) _).mpr (yc_sub_mem 3 5)

lemma val_vp_xK_sub_three_lt : val (some vp) (xK - 3) < 1 := by
  rw [val_vp_xK_sub]; exact WithZero.exp_lt_one_iff.mpr (by norm_num)

abbrev E3p : Divisor := 3 • oD - pointDiv vp

lemma E3p_none : E3p none = 3 := by simp [E3p, oD, pointDiv]

lemma E3p_vp : E3p (some vp) = -1 := by simp [E3p, oD, pointDiv]

lemma E3p_other {v : HeightOneSpectrum R} (hv : v ≠ vp) : E3p (some v) = 0 := by
  simp [E3p, oD, pointDiv, Ne.symm hv]

lemma sigma1_mem : xK - 3 ∈ L E3p := by
  intro q
  cases q with
  | none =>
    rw [val_none, vInf_xK_sub_three, E3p_none, WithZero.exp_le_exp]; norm_num
  | some v =>
    by_cases hv : v = vp
    · subst hv; rw [val_vp_xK_sub, E3p_vp]
    · rw [E3p_other hv, WithZero.exp_zero, xK_sub_three]
      exact val_some_algebraMap_le_one v _

lemma sigma2_mem : yK - 5 ∈ L E3p := by
  intro q
  cases q with
  | none =>
    rw [val_none, vInf_yK_sub_five, E3p_none]
  | some v =>
    by_cases hv : v = vp
    · subst hv; rw [E3p_vp]; exact le_exp_neg_one_of_lt_one val_vp_yK_sub_five_lt
    · rw [E3p_other hv, WithZero.exp_zero, yK_sub_five]
      exact val_some_algebraMap_le_one v _

lemma noCommonZero_E3p : NoCommonZero (xK - 3) E3p (yK - 5) E3p := by
  intro q
  cases q with
  | none => right; rw [val_none, vInf_yK_sub_five, E3p_none]
  | some v =>
    by_cases hv : v = vp
    · subst hv; left; rw [val_vp_xK_sub, E3p_vp]
    · rw [E3p_other hv, WithZero.exp_zero]
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      have hx : xc - algebraMap ℂ R 3 ∈ v.asIdeal := by
        have h1' : val (some v) (xK - 3) < 1 :=
          lt_of_le_of_ne (by rw [xK_sub_three]; exact val_some_algebraMap_le_one v _) h1
        rw [xK_sub_three, val_some] at h1'
        exact (v.valuation_lt_one_iff_mem (K := K) _).mp h1'
      have hy : yc - algebraMap ℂ R 5 ∈ v.asIdeal := by
        have h2' : val (some v) (yK - 5) < 1 :=
          lt_of_le_of_ne (by rw [yK_sub_five]; exact val_some_algebraMap_le_one v _) h2
        rw [yK_sub_five, val_some] at h2'
        exact (v.valuation_lt_one_iff_mem (K := K) _).mp h2'
      apply hv
      have hle : vp.asIdeal ≤ v.asIdeal := by
        change ptIdeal 3 5 ≤ v.asIdeal
        rw [ptIdeal, WeierstrassCurve.Affine.CoordinateRing.XYIdeal, Ideal.span_le,
          Set.insert_subset_iff, Set.singleton_subset_iff, ← xc_sub_eq, ← yc_sub_eq]
        exact ⟨hx, hy⟩
      exact HeightOneSpectrum.ext ((ptIdeal_isMaximal p_eq).eq_of_le v.isPrime.ne_top hle).symm

variable {D : Divisor}

lemma exists_decomp (hD : deg D ≤ 3) {g : K} (hg : g ∈ L (9 • oD - D - pointDiv vp)) :
    ∃ f₁ ∈ L (6 • oD - D), ∃ f₂ ∈ L (6 • oD - D), g = (xK - 3) * f₁ + (yK - 5) * f₂ := by
  have e1 : (D + 3 • oD) - (D + pointDiv vp) = E3p := by abel
  have h₁ : xK - 3 ∈ L ((D + 3 • oD) - (D + pointDiv vp)) := by rw [e1]; exact sigma1_mem
  have h₂ : yK - 5 ∈ L ((D + 3 • oD) - (D + pointDiv vp)) := by rw [e1]; exact sigma2_mem
  have hz : NoCommonZero (xK - 3) ((D + 3 • oD) - (D + pointDiv vp)) (yK - 5)
      ((D + 3 • oD) - (D + pointDiv vp)) := by rw [e1]; exact noCommonZero_E3p
  have hW : 1 ≤ deg (9 • oD - ((D + 3 • oD) + (D + 3 • oD) - (D + pointDiv vp))) := by
    simp only [map_sub, map_add, map_nsmul, deg_oD, deg_pointDiv, nsmul_eq_mul]; push_cast; omega
  have hG : 1 ≤ deg (9 • oD - (D + 3 • oD)) := by
    simp only [map_sub, map_add, map_nsmul, deg_oD, nsmul_eq_mul]; push_cast; omega
  have hsurj := twoα_surjective (G := 9 • oD) h₁ h₂ xK_sub_three_ne_zero yK_sub_five_ne_zero hz
    hW hG hG
  have hgU : g ∈ L (9 • oD - (D + pointDiv vp)) := by
    rw [show 9 • oD - (D + pointDiv vp) = 9 • oD - D - pointDiv vp by abel]; exact hg
  obtain ⟨⟨g₁, g₂⟩, hgg⟩ := hsurj ⟨g, hgU⟩
  have e2 : 9 • oD - (D + 3 • oD) = 6 • oD - D := by abel
  have hg₁ : (g₁ : K) ∈ L (6 • oD - D) := by rw [← e2]; exact g₁.2
  have hg₂ : (g₂ : K) ∈ L (6 • oD - D) := by rw [← e2]; exact g₂.2
  refine ⟨g₁, hg₁, g₂, hg₂, ?_⟩
  have := congrArg Subtype.val hgg
  rw [twoα_apply] at this
  exact this.symm

def mulU (S : Submodule ℂ K) (u : K) : S →ₗ[ℂ] K where
  toFun f := (f : K) * u
  map_add' f g := by simp [add_mul]
  map_smul' c f := by
    change (c • (f : K)) * u = c • ((f : K) * u)
    rw [smul_mul_assoc]

def evΩ (D : Divisor) : K →ₗ[K] ΩV (F D) where
  toFun u := ⟨(mulU _ u, mulU _ u), fun j => by
    apply LinearMap.ext; intro f
    change sec j * (f : K) * u = sec j * ((f : K) * u)
    ring⟩
  map_add' u v := by
    apply Subtype.ext; apply Prod.ext <;> (apply LinearMap.ext; intro f)
    · change (f : K) * (u + v) = (f : K) * u + (f : K) * v; ring
    · change (f : K) * (u + v) = (f : K) * u + (f : K) * v; ring
  map_smul' c u := by
    apply Subtype.ext; apply Prod.ext <;> (apply LinearMap.ext; intro f)
    · change (f : K) * (c * u) = c * ((f : K) * u); ring
    · change (f : K) * (c * u) = c * ((f : K) * u); ring

@[simp] lemma evΩ_fst (D : Divisor) (u : K) (f : (F D).V₀) :
    (evΩ D u).1.1 f = (f : K) * u := rfl

@[simp] lemma evΩ_snd (D : Divisor) (u : K) (g : (F D).V₁) :
    (evΩ D u).1.2 g = (g : K) * u := rfl

lemma L_ne_bot_of_deg_pos {E : Divisor} (hE : 1 ≤ deg E) : L E ≠ ⊥ := by
  intro h
  have := finrank_L hE
  rw [h, finrank_bot] at this
  omega

theorem evΩ_injective (hD : deg D ≤ 3) : Injective (evΩ D) := by
  intro u v huv
  have hne : L (6 • oD - D) ≠ ⊥ := L_ne_bot_of_deg_pos (by
    rw [map_sub, map_nsmul, deg_oD]; norm_num; omega)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have := congrArg (fun ω : ΩV (F D) => ω.1.1 ⟨f, hf⟩) huv
  simp only at this
  exact mul_left_cancel₀ hf0 this

section Surj

variable (hD : deg D ≤ 3) {g₀ : K} (hg₀ : g₀ ∈ L (9 • oD - D))
  (hg₀' : g₀ ∉ L (9 • oD - D - pointDiv vp))
include hD hg₀ hg₀'

abbrev incl (f : (F D).V₀) : (F D).V₁ := (F D).arr 0 f

omit hD hg₀ hg₀' in
lemma incl_val (f : (F D).V₀) : ((incl f : (F D).V₁) : K) = f := by
  change sec 0 * (f : K) = f
  simp [sec]

omit hD hg₀ hg₀' in
lemma fst_eq_snd_incl (ω : ΩV (F D)) (f : (F D).V₀) : ω.1.1 f = ω.1.2 (incl f) := by
  have h := congrArg (fun φ => φ f) (ω.2 0)
  change ω.1.2 ((F D).arr 0 f) = sec 0 • ω.1.1 f at h
  rw [h]; simp [sec]

lemma decomp_formula (g : (F D).V₁) : ∃ (c : ℂ) (f₁ f₂ : (F D).V₀), ∀ ω : ΩV (F D),
    ω.1.2 g = algebraMap ℂ K c * ω.1.2 ⟨g₀, hg₀⟩ + (xK - 3) * ω.1.1 f₁ + (yK - 5) * ω.1.1 f₂ := by
  have hdim : finrank ℂ (L (9 • oD - D)) ≤ finrank ℂ (L (9 • oD - D - pointDiv vp)) + 1 := by
    have h1 := finrank_L (D := 9 • oD - D) (by rw [map_sub, map_nsmul, deg_oD]; norm_num; omega)
    have h2 := finrank_L (D := 9 • oD - D - pointDiv vp) (by
      rw [map_sub, map_sub, map_nsmul, deg_oD, deg_pointDiv]; norm_num; omega)
    rw [map_sub, map_nsmul, deg_oD] at h1
    rw [map_sub, map_sub, map_nsmul, deg_oD, deg_pointDiv] at h2
    norm_num at h1 h2
    omega
  have hle : L (9 • oD - D - pointDiv vp) ≤ L (9 • oD - D) :=
    L_mono (sub_le_self _ (single_nonneg _))
  obtain ⟨c, hc⟩ := exists_sub_smul_mem hle hdim g.2 hg₀ hg₀'
  obtain ⟨f₁, hf₁, f₂, hf₂, hdec⟩ := exists_decomp hD hc
  refine ⟨c, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩, fun ω => ?_⟩
  have hgV : g = c • (⟨g₀, hg₀⟩ : (F D).V₁) + ((F D).arr 1 ⟨f₁, hf₁⟩ - (3 : ℂ) • incl ⟨f₁, hf₁⟩) +
      ((F D).arr 2 ⟨f₂, hf₂⟩ - (5 : ℂ) • incl ⟨f₂, hf₂⟩) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, mulMap_apply, incl]
    have e : (g : K) = c • g₀ + ((xK - 3) * f₁ + (yK - 5) * f₂) := by
      rw [← hdec]; abel
    rw [e]
    simp only [sec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def, one_mul]
    rw [show (algebraMap ℂ K 3) = 3 from map_ofNat _ 3, show (algebraMap ℂ K 5) = 5 from
      map_ofNat _ 5]
    ring
  have hx : ω.1.2 ((F D).arr 1 ⟨f₁, hf₁⟩) = xK * ω.1.1 ⟨f₁, hf₁⟩ := by
    have h := congrArg (fun φ => φ ⟨f₁, hf₁⟩) (ω.2 1)
    exact h
  have hy : ω.1.2 ((F D).arr 2 ⟨f₂, hf₂⟩) = yK * ω.1.1 ⟨f₂, hf₂⟩ := by
    have h := congrArg (fun φ => φ ⟨f₂, hf₂⟩) (ω.2 2)
    exact h
  rw [hgV, map_add, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hx, hy,
    ← fst_eq_snd_incl, ← fst_eq_snd_incl]
  simp only [Algebra.smul_def]
  rw [show (algebraMap ℂ K 3) = 3 from map_ofNat _ 3, show (algebraMap ℂ K 5) = 5 from
    map_ofNat _ 5]
  ring

def Bd (ω : ΩV (F D)) : Prop := ∀ g : (F D).V₁, val (some vp) (ω.1.2 g) ≤ 1

omit hD hg₀ hg₀' in
lemma val_vp_le_of_mem {E : Divisor} {g : K} (hg : g ∈ L E) :
    val (some vp) g ≤ WithZero.exp (E (some vp)) := hg _

omit hD in
lemma val_g₀ : val (some vp) g₀ = WithZero.exp (-D (some vp)) := by
  have h := val_eq_of_not_mem hg₀ hg₀'
  rw [h]; simp [oD]

omit hD hg₀ in
lemma g₀_ne_zero : g₀ ≠ 0 := fun h => hg₀' (h ▸ Submodule.zero_mem _)

omit hD in
lemma Bd_tilde : Bd (evΩ D g₀⁻¹) := by
  intro g
  rw [evΩ_snd, Valuation.map_mul, map_inv₀, val_g₀ hg₀ hg₀']
  have hg := val_vp_le_of_mem g.2
  have e : (9 • oD - D) (some vp) = -D (some vp) := by simp [oD]
  rw [e] at hg
  calc val (some vp) (g : K) * (WithZero.exp (-D (some vp)))⁻¹
      ≤ WithZero.exp (-D (some vp)) * (WithZero.exp (-D (some vp)))⁻¹ := mul_le_mul_left hg _
    _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero

omit hD hg₀ hg₀' in
lemma Bd_sub_smul {ω η : ΩV (F D)} (hω : Bd ω) (hη : Bd η) (c : ℂ) :
    Bd (ω - algebraMap ℂ K c • η) := by
  intro g
  change val (some vp) (ω.1.2 g - algebraMap ℂ K c * η.1.2 g) ≤ 1
  refine (Valuation.map_sub _ _ _).trans (max_le (hω g) ?_)
  rw [Valuation.map_mul]
  exact mul_le_one' (val_algebraMap_C_le_one _ c) (hη g)

lemma exists_reduce {ω : ΩV (F D)} (hω : Bd ω) : ∃ c : ℂ,
    Bd ((xK - 3)⁻¹ • (ω - algebraMap ℂ K c • evΩ D g₀⁻¹)) := by
  have hg0 : val (some vp) (ω.1.2 ⟨g₀, hg₀⟩) ≤ 1 := hω _
  obtain ⟨c, hc⟩ := exists_val_sub_lt (some vp) hg0
  refine ⟨c, fun g => ?_⟩
  set η := ω - algebraMap ℂ K c • evΩ D g₀⁻¹ with hη
  have hηB : Bd η := Bd_sub_smul hω (Bd_tilde hg₀ hg₀') c
  have hη0 : val (some vp) (η.1.2 ⟨g₀, hg₀⟩) < 1 := by
    change val (some vp) (ω.1.2 ⟨g₀, hg₀⟩ - algebraMap ℂ K c * (g₀ * g₀⁻¹)) < 1
    rwa [mul_inv_cancel₀ (g₀_ne_zero hg₀'), mul_one]
  obtain ⟨c', f₁, f₂, hdec⟩ := decomp_formula hD hg₀ hg₀' g
  have hηg : val (some vp) (η.1.2 g) < 1 := by
    rw [hdec η]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_mul]
      exact Right.mul_lt_one_of_le_of_lt (val_algebraMap_C_le_one _ c') hη0
    · rw [Valuation.map_mul, fst_eq_snd_incl]
      exact mul_lt_one_of_lt_of_le val_vp_xK_sub_three_lt (hηB _)
    · rw [Valuation.map_mul, fst_eq_snd_incl]
      exact mul_lt_one_of_lt_of_le val_vp_yK_sub_five_lt (hηB _)
  change val (some vp) ((xK - 3)⁻¹ * η.1.2 g) ≤ 1
  rw [Valuation.map_mul, map_inv₀, val_vp_xK_sub, ← WithZero.exp_neg, neg_neg]
  have := le_exp_neg_one_of_lt_one hηg
  calc WithZero.exp 1 * val (some vp) (η.1.2 g) ≤ WithZero.exp 1 * WithZero.exp (-1) := by
        exact mul_le_mul_right this _
    _ = 1 := by rw [← WithZero.exp_add]; simp

def minor (g : (F D).V₁) (ω : ΩV (F D)) : K := ω.1.2 g * g₀ - ω.1.2 ⟨g₀, hg₀⟩ * g

omit hD hg₀' in
lemma minor_add_smul (g : (F D).V₁) (k k' : K) (ω ω' : ΩV (F D)) :
    minor hg₀ g (k • ω + k' • ω') = k * minor hg₀ g ω + k' * minor hg₀ g ω' := by
  unfold minor
  change (k * ω.1.2 g + k' * ω'.1.2 g) * g₀ - (k * ω.1.2 ⟨g₀, hg₀⟩ + k' * ω'.1.2 ⟨g₀, hg₀⟩) * g = _
  ring

omit hD in
lemma minor_tilde (g : (F D).V₁) : minor hg₀ g (evΩ D g₀⁻¹) = 0 := by
  unfold minor
  rw [evΩ_snd, evΩ_snd]
  have h0 := g₀_ne_zero hg₀'
  field_simp
  ring

omit hD in
lemma minor_bound (g : (F D).V₁) {ω : ΩV (F D)} (hω : Bd ω) :
    val (some vp) (minor hg₀ g ω) ≤ WithZero.exp (-D (some vp)) := by
  unfold minor
  have hg := val_vp_le_of_mem g.2
  have e : (9 • oD - D) (some vp) = -D (some vp) := by simp [oD]
  rw [e] at hg
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, val_g₀ hg₀ hg₀']
    exact mul_le_of_le_one_left' (hω g)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hω _)).trans hg

lemma minor_eq_zero_of_Bd (g : (F D).V₁) {ω : ΩV (F D)} (hω : Bd ω) : minor hg₀ g ω = 0 := by
  apply eq_zero_of_val_le (some vp) (-D (some vp))
  intro n
  induction n generalizing ω with
  | zero => simpa using minor_bound hg₀ hg₀' g hω
  | succ n ih =>
    obtain ⟨c, hc⟩ := exists_reduce hD hg₀ hg₀' hω
    set η := (xK - 3)⁻¹ • (ω - algebraMap ℂ K c • evΩ D g₀⁻¹)
    have hωη : ω = algebraMap ℂ K c • evΩ D g₀⁻¹ + (xK - 3) • η := by
      simp only [η, smul_smul, mul_inv_cancel₀ xK_sub_three_ne_zero, one_smul]
      abel
    rw [hωη, minor_add_smul, minor_tilde hg₀ hg₀', mul_zero, zero_add, Valuation.map_mul,
      val_vp_xK_sub]
    have := ih hc
    calc WithZero.exp (-1) * val (some vp) (minor hg₀ g η)
        ≤ WithZero.exp (-1) * WithZero.exp (-D (some vp) - n) := mul_le_mul_right this _
      _ = WithZero.exp (-D (some vp) - ↑(n + 1)) := by
          rw [← WithZero.exp_add]; congr 1; push_cast; ring

lemma minor_eq_zero (g : (F D).V₁) (ω : ΩV (F D)) : minor hg₀ g ω = 0 := by
  obtain ⟨E, -, hE⟩ := exists_bound_linearMap ω.1.2
  set m := (E (some vp)).toNat
  have hB : Bd ((xK - 3) ^ m • ω) := by
    intro g'
    change val (some vp) ((xK - 3) ^ m * ω.1.2 g') ≤ 1
    rw [Valuation.map_mul, Valuation.map_pow, val_vp_xK_sub, ← WithZero.exp_nsmul]
    have h1 : val (some vp) (ω.1.2 g') ≤ WithZero.exp (E (some vp)) := hE g' _
    calc WithZero.exp (m • (-1 : ℤ)) * val (some vp) (ω.1.2 g')
        ≤ WithZero.exp (m • (-1 : ℤ)) * WithZero.exp (E (some vp)) := mul_le_mul_right h1 _
      _ = WithZero.exp (m • (-1 : ℤ) + E (some vp)) := by rw [WithZero.exp_add]
      _ ≤ 1 := by
          rw [← WithZero.exp_zero, WithZero.exp_le_exp, nsmul_eq_mul]
          have : (E (some vp) : ℤ) ≤ m := Int.self_le_toNat _
          linarith
  have h := minor_eq_zero_of_Bd hD hg₀ hg₀' g hB
  have h2 : minor hg₀ g ((xK - 3) ^ m • ω) = (xK - 3) ^ m * minor hg₀ g ω := by
    have := minor_add_smul hg₀ g ((xK - 3) ^ m) 0 ω 0
    simpa using this
  rw [h2] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ xK_sub_three_ne_zero)

lemma eq_evΩ (ω : ΩV (F D)) : ω = evΩ D (ω.1.2 ⟨g₀, hg₀⟩ / g₀) := by
  have h0 := g₀_ne_zero hg₀'
  have hsnd : ∀ g : (F D).V₁, ω.1.2 g = (g : K) * (ω.1.2 ⟨g₀, hg₀⟩ / g₀) := by
    intro g
    have h := minor_eq_zero hD hg₀ hg₀' g ω
    unfold minor at h
    field_simp
    linear_combination h
  apply Subtype.ext
  apply Prod.ext
  · apply LinearMap.ext; intro f
    rw [evΩ_fst, fst_eq_snd_incl, hsnd, incl_val]
  · apply LinearMap.ext; intro g
    rw [evΩ_snd, hsnd]

end Surj

theorem evΩ_surjective (hD : deg D ≤ 3) : Surjective (evΩ D) := by
  have h2 : 2 ≤ deg (9 • oD - D) := by rw [map_sub, map_nsmul, deg_oD]; norm_num; omega
  obtain ⟨g₀, hg₀, hg₀'⟩ := IsConcreteLE.exists_of_lt (L_sub_single_lt h2 (some vp))
  exact fun ω => ⟨_, (eq_evΩ hD hg₀ hg₀' ω).symm⟩

def evIso (hD : deg D ≤ 3) : K ≃ₗ[K] ΩV (F D) :=
  LinearEquiv.ofBijective (evΩ D) ⟨evΩ_injective hD, evΩ_surjective hD⟩

theorem finrank_ΩV_F (hD : deg D ≤ 3) : finrank K (ΩV (F D)) = 1 := by
  rw [← (evIso hD).finrank_eq, finrank_self]

lemma Paff_le_of_affine {E E' : Divisor} (h : ∀ v, E (some v) ≤ E' (some v)) :
    Paff E ≤ Paff E' := by
  intro f hf q hq
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hq
  exact (hf (some v) hq).trans (WithZero.exp_le_exp.mpr (h v))

theorem evΩ_mem_PV_iff (hD : deg D ≤ 3) (u : K) : evΩ D u ∈ PV (F D) ↔ u ∈ Paff D := by
  constructor
  · intro h q hq
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hq
    have h6 : 2 ≤ deg (6 • oD - D) := by rw [map_sub, map_nsmul, deg_oD]; norm_num; omega
    obtain ⟨f, hf, hfv⟩ := exists_exact_val h6 (some v)
    have h1 : val (some v) ((f : K) * u) ≤ WithZero.exp 0 := h.1 ⟨f, hf⟩ (some v) hq
    have h2 := val_le_of_mul hfv h1
    have e : (0 : ℤ) - (6 • oD - D) (some v) = D (some v) := by simp [oD]
    rwa [e] at h2
  · intro hu
    refine ⟨fun f => ?_, fun g => ?_⟩
    · have := mul_mem_LS (mem_LS_of_mem_L (S := {q | q ≠ none}) f.2) hu
      exact Paff_le_of_affine (fun v => by simp [oD]) this
    · have := mul_mem_LS (mem_LS_of_mem_L (S := {q | q ≠ none}) g.2) hu
      exact Paff_le_of_affine (fun v => by simp [oD]) this

theorem evΩ_mem_ΛV_iff (hD : deg D ≤ 3) (u : K) : evΩ D u ∈ ΛV (F D) ↔ u ∈ Λinf D := by
  constructor
  · intro h q hq
    rw [Set.mem_singleton_iff.mp hq]
    have h6 : 2 ≤ deg (6 • oD - D) := by rw [map_sub, map_nsmul, deg_oD]; norm_num; omega
    obtain ⟨f, hf, hfv⟩ := exists_exact_val h6 none
    have h1 : val none ((f : K) * u) ≤ WithZero.exp ((6 • oD : Divisor) none) :=
      h.1 ⟨f, hf⟩ none rfl
    have h2 := val_le_of_mul hfv h1
    have e : (6 • oD : Divisor) none - (6 • oD - D) none = D none := by simp
    rwa [e] at h2
  · intro hu
    refine ⟨fun f => ?_, fun g => ?_⟩
    · have := mul_mem_LS (mem_LS_of_mem_L (S := {none}) f.2) hu
      rwa [sub_add_cancel] at this
    · have := mul_mem_LS (mem_LS_of_mem_L (S := {none}) g.2) hu
      rwa [sub_add_cancel] at this

lemma map_evIso_Paff (hD : deg D ≤ 3) :
    (Paff D).map (((evIso hD : K →ₗ[K] ΩV (F D))).restrictScalars ℂ) = PV (F D) := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact (evΩ_mem_PV_iff hD u).mpr hu
  · intro ω hω
    obtain ⟨u, rfl⟩ := evΩ_surjective hD ω
    exact ⟨u, (evΩ_mem_PV_iff hD u).mp hω, rfl⟩

lemma map_evIso_Λinf (hD : deg D ≤ 3) :
    (Λinf D).map (((evIso hD : K →ₗ[K] ΩV (F D))).restrictScalars ℂ) = ΛV (F D) := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact (evΩ_mem_ΛV_iff hD u).mpr hu
  · intro ω hω
    obtain ⟨u, rfl⟩ := evΩ_surjective hD ω
    exact ⟨u, (evΩ_mem_ΛV_iff hD u).mp hω, rfl⟩

theorem χΦ_F (hD : deg D ≤ 3) : χΦ (F D) = (lineLP D).χ :=
  (LPair.χ_congr (lineLP D) (PhiLP (F D)) ((evIso hD).restrictScalars ℂ)
    (map_evIso_Paff hD) (map_evIso_Λinf hD)).symm

end Curve

end

end B0078
