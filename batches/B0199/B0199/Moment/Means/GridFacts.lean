module

public import B0199.Moment.Means.LevelFields
public import B0199.Moment.Means.PaddedTuples
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube NumberField
open Filter Topology

variable {D : Datum} {m : ℕ}

def gridB (H : ℝ) : ℝ := Real.log (Real.log H)

def gridZ (H : ℝ) : ℝ := Real.exp (gridB H ^ 8)

def gridSize (D : Datum) (H : ℝ) (k : ℤ) : ℤ :=
  ⌈2 * (Module.finrank ℚ D.F : ℝ) * gridZ H * (1 + Real.exp (-gridB H ^ 2)) ^ (k + 1)⌉

abbrev GridShape (D : Datum) (m : ℕ) := (PrimeIdeal D.F →₀ ZMod D.p) × List (GridRecord D m)

def GridValid (D : Datum) (m : ℕ) (H : ℝ) (σ : GridShape D m) : Prop :=
  σ.2.Pairwise (fun x y => x.1 < y.1) ∧ (∀ x ∈ σ.2, 0 ≤ x.1 ∧ x.2.2 ≠ 0) ∧
    ∀ q ∈ σ.1.support, q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] ∧
      primeNorm q ≤ gridZ H

def gridTuples (D : Datum) (m : ℕ) (H : ℝ) (σ : GridShape D m) : Set (List (PrimeIdeal D.F)) :=
  {x | GridValid D m H σ ∧ List.Forall₂ (fun q e => q ∈ candP D m H e) x σ.2}

def gridFibre (D : Datum) (m : ℕ) (σ : GridShape D m) (x : List (PrimeIdeal D.F)) :
    Set (PChar D.p D.F D.L) :=
  {χ | χ.1 ≠ 1 ∧ supportSet D.p D.L (enlargedSet D) χ = ↑σ.1.support ∪ {q | q ∈ x} ∧
    (∀ q ∈ σ.1.support, Multiplicative.toAdd (χ.1 (selTau D q)) = σ.1 q) ∧
    List.Forall₂ (fun q e => Multiplicative.toAdd (χ.1 (selTau D q)) = e.2.2) x σ.2}

open scoped Classical in
def GridRegular (D : Datum) (m : ℕ) (H : ℝ) (σ : GridShape D m) : Prop :=
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  let cell : PrimeIdeal D.F → ℤ := fun q => ⌊Real.log (primeNorm q / Z) / Real.log θ⌋
  let ll : PrimeIdeal D.F → ℝ := fun q =>
    if primeNorm q ≤ Z then Real.log (Real.log (primeNorm q))
    else Real.log (Real.log (Z * θ ^ cell q))
  let level : ℤ → ℝ := fun k => Real.log (Real.log (Z * θ ^ k))
  let Ks := levelFields D m
  let Is := windowList m
  GridValid D m H σ ∧ ((σ.1.support.card + σ.2.length : ℕ) : ℝ) ≤ (regConstK D m).1 * b ∧
    (σ.1.support.card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
    (∀ t : ℝ, (((σ.1.support.filter fun q => t ≤ ll q ∧ ll q ≤ t + (regConstK D m).2).card +
        σ.2.countP (fun x => t ≤ level x.1 ∧ level x.1 ≤ t + (regConstK D m).2) : ℕ) : ℝ) ≤
      b ^ (1 / 5 : ℝ)) ∧
    (σ.2.map fun x => Z * θ ^ (x.1 + 1)).prod * Arith.setNorm σ.1.support ≤ H ∧
    ∀ m' : Fin Ks.length, ∀ I ∈ Is,
      ((σ.2.countP fun x => (I b).1 ≤ level x.1 ∧ level x.1 < (I b).2 ∧ x.2.1 m' = true : ℕ)
        : ℝ) ≥ ((I b).2 - (I b).1) / (8 * Module.finrank D.F (Ks.get m'))

def GridFacts (D : Datum) (m : ℕ) (C : ℝ) (E : ℕ) (H : ℝ) : Prop :=
  {σ | GridRegular D m H σ}.Finite ∧
  (∀ σ, GridRegular D m H σ → (gridTuples D m H σ).Finite ∧
    ∀ x ∈ gridTuples D m H σ, (gridFibre D m σ x).Finite) ∧
  (∀ Φ : PChar D.p D.F D.L → ℂ,
    ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
        (regConstK D m).2 H χ}, Φ χ =
      ∑ᶠ σ ∈ {σ | GridRegular D m H σ}, ∑ᶠ x ∈ gridTuples D m H σ,
        ∑ᶠ χ ∈ gridFibre D m σ x, Φ χ) ∧
  (∀ σ x, (gridFibre D m σ x).encard ≤ E) ∧
  (∀ k : ℤ, (({q | q ∉ enlargedSet D ∧ gridZ H < primeNorm q ∧ cellOf H q = k} :
      Set (PrimeIdeal D.F)).ncard : ℤ) ≤ gridSize D H k) ∧
  (∑ᶠ σ ∈ {σ | GridRegular D m H σ}, (σ.2.map fun x => (gridSize D H x.1 : ℝ)).prod) ≤
    H * Real.exp (C * gridB H ^ 3)

theorem eventually_rpow_mul_le {a c K : ℝ} (hac : a < c) :
    ∀ᶠ b : ℝ in atTop, K * b ^ a ≤ b ^ c := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hac)).eventually_ge_atTop K,
    eventually_gt_atTop 0] with b hb hb0
  have e : b ^ c = b ^ a * b ^ (c - a) := by
    rw [← Real.rpow_add hb0]
    ring_nf
  rw [e, mul_comm K]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hb0.le _)

theorem eventually_rpow_le_mul {a : ℝ} (ha : a < 1) :
    ∀ᶠ b : ℝ in atTop, b ^ a ≤ 0.9 * b := by
  filter_upwards [eventually_rpow_mul_le (K := 10 / 9)
      (show a ⊔ (1 / 2) < 1 by rw [max_lt_iff]; exact ⟨ha, by norm_num⟩),
    eventually_ge_atTop 1] with b hb h1
  have h2 : b ^ a ≤ b ^ (a ⊔ (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
  have h3 : b ^ (1 : ℝ) = b := Real.rpow_one b
  rw [h3] at hb
  linarith

theorem rpow_mono_of_one_le {b a c : ℝ} (hb : 1 ≤ b) (h : a ≤ c) : b ^ a ≤ b ^ c :=
  Real.rpow_le_rpow_of_exponent_le hb h

theorem windowList_bounds (m : ℕ) (hm : 3 ≤ m) : ∀ I ∈ windowList m, ∀ᶠ b : ℝ in atTop,
    b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧ 1 * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1 := by
  intro I hI
  have hm2 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
  unfold windowList at hI
  rcases List.mem_append.1 hI with hI | hI
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hI
    have hi' : (i : ℝ) + 1 ≤ ((m - 2 : ℕ) : ℝ) := by
      exact_mod_cast (List.mem_range.1 hi : i < m - 2)
    filter_upwards [eventually_rpow_mul_le (K := ((m - 2 : ℕ) : ℝ) + 1)
        (show (0.35 : ℝ) < 0.45 by norm_num),
      eventually_rpow_le_mul (show (0.45 : ℝ) < 1 by norm_num), eventually_ge_atTop 1]
      with b h1 h2 hb
    have huv : b ^ (0.35 : ℝ) ≤ b ^ (0.45 : ℝ) := rpow_mono_of_one_le hb (by norm_num)
    set u := b ^ (0.35 : ℝ)
    set v := b ^ (0.45 : ℝ)
    set ℓ := (v - u) / ((m - 2 : ℕ) : ℝ)
    have hℓ : 0 ≤ ℓ := div_nonneg (by linarith) hm2.le
    have hℓu : u ≤ ℓ := by
      rw [le_div_iff₀ hm2]
      nlinarith
    have hv : u + ((m - 2 : ℕ) : ℝ) * ℓ = v := by
      simp only [ℓ]
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · show u ≤ u + (i : ℝ) * ℓ
      have : 0 ≤ (i : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ
      linarith
    · show u + ((i : ℝ) + 1) * ℓ ≤ 0.9 * b
      have : ((i : ℝ) + 1) * ℓ ≤ ((m - 2 : ℕ) : ℝ) * ℓ := mul_le_mul_of_nonneg_right hi' hℓ
      linarith
    · show 1 * u ≤ u + ((i : ℝ) + 1) * ℓ - (u + (i : ℝ) * ℓ)
      linarith
  · rcases List.mem_cons.1 hI with rfl | hI
    · filter_upwards [eventually_rpow_mul_le (K := 2) (show (0.72 : ℝ) < 0.76 by norm_num),
        eventually_rpow_le_mul (show (0.76 : ℝ) < 1 by norm_num), eventually_ge_atTop 1]
        with b h1 h2 hb
      have e1 : b ^ (0.35 : ℝ) ≤ b ^ (0.72 : ℝ) := rpow_mono_of_one_le hb (by norm_num)
      refine ⟨e1, h2, ?_⟩
      show 1 * b ^ (0.35 : ℝ) ≤ b ^ (0.76 : ℝ) - b ^ (0.72 : ℝ)
      linarith
    · rcases List.mem_cons.1 hI with rfl | hI
      · filter_upwards [eventually_rpow_mul_le (K := 2) (show (0.84 : ℝ) < 0.9 by norm_num),
          eventually_rpow_le_mul (show (0.9 : ℝ) < 1 by norm_num), eventually_ge_atTop 1]
          with b h1 h2 hb
        have e1 : b ^ (0.35 : ℝ) ≤ b ^ (0.84 : ℝ) := rpow_mono_of_one_le hb (by norm_num)
        refine ⟨e1, h2, ?_⟩
        show 1 * b ^ (0.35 : ℝ) ≤ b ^ (0.9 : ℝ) - b ^ (0.84 : ℝ)
        linarith
      · simp at hI

theorem regConstK_spec (hSM : Arith.SupportMomentsP) (hlat : Main.LowLatticesSpec)
    (hcol : Main.LowColumnsSpec) (hζ : Main.ZetaSpec) (hcount : Arith.CocycleCountP)
    (hbig : Arith.EnlargedSetSpec) (D : Datum) (m : ℕ) (hm : 3 ≤ m) :
    IsRegularityConstant D (levelFields D m) (windowList m) (regConstK D m) := by
  obtain ⟨C₀, w, hC₀, hw, hM, -⟩ := hSM D.p D.F D.L (enlargedSet D) (hbig D).2.1
    (levelFields D m) (levelFields_spec hlat hcol hζ hcount hbig D m) (windowList m) 1 one_pos
    (windowList_bounds m hm)
  exact Classical.epsilon_spec (p := IsRegularityConstant D (levelFields D m) (windowList m))
    ⟨(C₀, w), hC₀, hw, hM⟩

theorem gridFacts_of (hGD : Arith.GridDecompositionP) (hSM : Arith.SupportMomentsP)
    (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec) (hζ : Main.ZetaSpec)
    (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) (htame : Local.TameGeneratorP)
    (D : Datum) (m : ℕ) (hm : 3 ≤ m) :
    ∃ (C : ℝ) (E : ℕ), ∀ᶠ H : ℝ in atTop, GridFacts D m C E H := by
  have hreg := regConstK_spec hSM hlat hcol hζ hcount hbig D m hm
  obtain ⟨C, E, hev⟩ := hGD D.p D.F D.L (enlargedSet D) (hbig D).2.1 (levelFields D m)
    (levelFields_spec hlat hcol hζ hcount hbig D m) (windowList m) 1 one_pos
    (windowList_bounds m hm) (regConstK D m).1 (regConstK D m).2 hreg.1 hreg.2.1 (zetaL D)
    (selTau D) (hζ D) (fun q hq _ => (htame D q (fun h => hq ((hbig D).2.1 q h))).1)
  refine ⟨C, E, ?_⟩
  filter_upwards [hev] with H hH
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -, -⟩ := hH
  exact ⟨h2, h3, h4, h5, h6, h7⟩

theorem exists_gridShape {C : ℝ} {E : ℕ} {H : ℝ} (hG : GridFacts D m C E H)
    {χ₀ : PChar D.p D.F D.L} (h1 : χ₀ ∈ charSample D.p D.L (enlargedSet D) H)
    (h2 : Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H χ₀) :
    ∃ σ, GridRegular D m H σ ∧ ∃ x ∈ gridTuples D m H σ, χ₀ ∈ gridFibre D m σ x := by
  classical
  by_contra hne
  simp only [not_exists, not_and] at hne
  have h := hG.2.2.1 fun χ => if χ = χ₀ then 1 else 0
  have hl : ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
        (regConstK D m).2 H χ}, (if χ = χ₀ then (1 : ℂ) else 0) = 1 := by
    rw [finsum_mem_def, finsum_eq_single _ χ₀]
    · simp [h1, h2]
    · intro χ hχ
      simp [Set.indicator_apply, hχ]
  have hr : ∑ᶠ σ ∈ {σ | GridRegular D m H σ}, ∑ᶠ x ∈ gridTuples D m H σ,
      ∑ᶠ χ ∈ gridFibre D m σ x, (if χ = χ₀ then (1 : ℂ) else 0) = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun σ hσ => ?_
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    refine finsum_mem_eq_zero_of_forall_eq_zero fun χ hχ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd hχ (hne σ hσ x hx)
  rw [hl, hr] at h
  exact one_ne_zero h

end B0199.Moment.Means
