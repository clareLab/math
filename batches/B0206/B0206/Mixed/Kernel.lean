module

public import B0206.Defs.Couple
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0206.Mixed

open Finset

section Couple

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

theorem normFun_zero {N : E → ℝ} (hN : IsNormFun N) : N 0 = 0 := by
  have h := hN.smul 0 0
  simpa using h

theorem normFun_neg {N : E → ℝ} (hN : IsNormFun N) (f : E) : N (-f) = N f := by
  have h := hN.smul (-1) f
  simpa using h

theorem normFun_sub_comm {N : E → ℝ} (hN : IsNormFun N) (f g : E) : N (f - g) = N (g - f) := by
  rw [← normFun_neg hN, neg_sub]

theorem normFun_sum_le {N : E → ℝ} (hN : IsNormFun N) {ι : Type*} (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normFun_zero hN]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hN.add_le _ _).trans (by linarith)

theorem normFun_comp {N : E' → ℝ} (hN : IsNormFun N) (L : E →ₗ[ℝ] E')
    (hL : Function.Injective L) : IsNormFun (fun x => N (L x)) where
  nonneg f := hN.nonneg _
  add_le f g := by simpa using hN.add_le (L f) (L g)
  smul c f := by simpa using hN.smul c (L f)
  eq_zero f h := hL (by rw [map_zero]; exact hN.eq_zero _ h)

variable {A B : E → ℝ}

theorem kFun_bddBelow (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    BddBelow (Set.range fun g => A g + t * B (f - g)) :=
  ⟨0, by
    rintro _ ⟨g, rfl⟩
    exact add_nonneg (hA.nonneg g) (mul_nonneg ht (hB.nonneg _))⟩

theorem kFun_le (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f g : E) :
    kFun A B t f ≤ A g + t * B (f - g) :=
  ciInf_le (kFun_bddBelow hA hB ht f) g

theorem kFun_nonneg (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    0 ≤ kFun A B t f :=
  le_ciInf fun g => add_nonneg (hA.nonneg g) (mul_nonneg ht (hB.nonneg _))

theorem kFun_le_left (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    kFun A B t f ≤ A f := by
  have h := kFun_le hA hB ht f f
  rwa [sub_self, (normFun_zero hB), mul_zero, add_zero] at h

theorem kFun_le_right (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f : E) :
    kFun A B t f ≤ t * B f := by
  have h := kFun_le hA hB ht f 0
  rwa [sub_zero, (normFun_zero hA), zero_add] at h

theorem kFun_zero (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) :
    kFun A B t 0 = 0 :=
  le_antisymm ((kFun_le_left hA hB ht 0).trans_eq (normFun_zero hA)) (kFun_nonneg hA hB ht 0)

theorem kFun_add_le (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) (f₁ f₂ : E) :
    kFun A B t (f₁ + f₂) ≤ kFun A B t f₁ + kFun A B t f₂ := by
  have key : ∀ g₁ g₂, kFun A B t (f₁ + f₂) ≤
      (A g₁ + t * B (f₁ - g₁)) + (A g₂ + t * B (f₂ - g₂)) := by
    intro g₁ g₂
    have h1 := kFun_le hA hB ht (f₁ + f₂) (g₁ + g₂)
    have h2 := hA.add_le g₁ g₂
    have h3 := hB.add_le (f₁ - g₁) (f₂ - g₂)
    rw [show f₁ + f₂ - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) by abel] at h1
    nlinarith
  have h1 : ∀ g₁, kFun A B t (f₁ + f₂) - (A g₁ + t * B (f₁ - g₁)) ≤ kFun A B t f₂ :=
    fun g₁ => le_ciInf fun g₂ => by linarith [key g₁ g₂]
  have h2 : kFun A B t (f₁ + f₂) - kFun A B t f₂ ≤ kFun A B t f₁ :=
    le_ciInf fun g₁ => by linarith [h1 g₁]
  linarith

theorem kFun_sum_le (hA : IsNormFun A) (hB : IsNormFun B) {t : ℝ} (ht : 0 ≤ t) {ι : Type*}
    (s : Finset ι) (F : ι → E) : kFun A B t (∑ j ∈ s, F j) ≤ ∑ j ∈ s, kFun A B t (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kFun_zero hA hB ht]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (kFun_add_le hA hB ht _ _).trans (by linarith)

theorem kFun_map_le {A' B' : E' → ℝ} (hA' : IsNormFun A')
    (hB' : IsNormFun B') (L : E →ₗ[ℝ] E') {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hLA : ∀ g, A' (L g) ≤ c * A g) (hLB : ∀ g, B' (L g) ≤ c * B g) (f : E) :
    kFun A' B' t (L f) ≤ c * kFun A B t f := by
  have key : ∀ g, kFun A' B' t (L f) ≤ c * (A g + t * B (f - g)) := by
    intro g
    have h1 := kFun_le hA' hB' ht (L f) (L g)
    rw [← map_sub] at h1
    have h2 := hLA g
    have h3 := hLB (f - g)
    nlinarith
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    simpa using key 0
  · rw [← div_le_iff₀' hpos]
    exact le_ciInf fun g => by rw [div_le_iff₀' hpos]; exact key g

theorem kFun_mono_norms {A' B' : E → ℝ}
    (hA' : IsNormFun A') (hB' : IsNormFun B') {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hLA : ∀ g, A' g ≤ c * A g) (hLB : ∀ g, B' g ≤ c * B g) (f : E) :
    kFun A' B' t f ≤ c * kFun A B t f :=
  kFun_map_le hA' hB' LinearMap.id hc ht hLA hLB f

end Couple

section Series

theorem tsum_rpow_le_of_le {p : ℝ} (hp : 0 < p) {F G : ℤ → ℝ} (hF : ∀ l, 0 ≤ F l)
    (hFG : ∀ l, F l ≤ G l) (hG : Summable fun l => G l ^ p) :
    (∑' l, F l ^ p) ^ (1 / p) ≤ (∑' l, G l ^ p) ^ (1 / p) := by
  have hle : ∀ l, F l ^ p ≤ G l ^ p := fun l => Real.rpow_le_rpow (hF l) (hFG l) hp.le
  have hFs : Summable fun l => F l ^ p :=
    Summable.of_nonneg_of_le (fun l => Real.rpow_nonneg (hF l) _) hle hG
  exact Real.rpow_le_rpow (tsum_nonneg fun l => Real.rpow_nonneg (hF l) _)
    (hFs.tsum_le_tsum hle hG) (by positivity)

theorem sum_shift_le_tsum {k : ℤ → ℝ} (hk0 : ∀ m, 0 ≤ k m) (hk : Summable k) (S : Finset ℤ)
    (l : ℤ) : ∑ j ∈ S, k (j - l) ≤ ∑' m, k m := by
  have hinj : Set.InjOn (fun j : ℤ => j - l) S := fun a _ b _ h => by simpa using h
  rw [← Finset.sum_image (f := k) hinj]
  exact hk.sum_le_tsum _ fun m _ => hk0 m

theorem young_one {k : ℤ → ℝ} {κ : ℝ} (hk : HasSum k κ) (S : Finset ℤ) (a : ℤ → ℝ) :
    HasSum (fun l => ∑ j ∈ S, k (j - l) * a j) (κ * ∑ j ∈ S, a j) := by
  rw [Finset.mul_sum]
  refine hasSum_sum fun j _ => ?_
  have h : HasSum (fun l => k (j - l)) κ := by
    have := (Equiv.hasSum_iff (Equiv.subLeft j)).mpr hk
    simpa [Function.comp_def] using this
  exact h.mul_right (a j)

theorem young_rpow {k : ℤ → ℝ} {κ : ℝ} (hk0 : ∀ m, 0 ≤ k m) (hk : HasSum k κ) {p : ℝ}
    (hp : 1 ≤ p) (S : Finset ℤ) {u : ℤ → ℝ} (hu : ∀ j, 0 ≤ u j) :
    Summable (fun l => (∑ j ∈ S, k (j - l) * u j) ^ p) ∧
      ∑' l, (∑ j ∈ S, k (j - l) * u j) ^ p ≤ κ ^ p * ∑ j ∈ S, u j ^ p := by
  have hκ : 0 ≤ κ := by simpa using hasSum_le (fun m => hk0 m) hasSum_zero hk
  have hpt : ∀ l, (∑ j ∈ S, k (j - l) * u j) ^ p ≤
      κ ^ (p - 1) * ∑ j ∈ S, k (j - l) * u j ^ p := by
    intro l
    have h1 := Real.inner_le_weight_mul_Lp_of_nonneg S hp (fun j => k (j - l)) u
      (fun j => hk0 _) hu
    have hw : 0 ≤ ∑ j ∈ S, k (j - l) := sum_nonneg fun j _ => hk0 _
    have hw2 : ∑ j ∈ S, k (j - l) ≤ κ := by
      rw [← hk.tsum_eq]; exact sum_shift_le_tsum hk0 hk.summable S l
    have hs0 : 0 ≤ ∑ j ∈ S, k (j - l) * u j := sum_nonneg fun j _ => mul_nonneg (hk0 _) (hu j)
    have hq0 : 0 ≤ ∑ j ∈ S, k (j - l) * u j ^ p :=
      sum_nonneg fun j _ => mul_nonneg (hk0 _) (Real.rpow_nonneg (hu j) _)
    have hp0 : 0 < p := by linarith
    calc (∑ j ∈ S, k (j - l) * u j) ^ p
        ≤ ((∑ j ∈ S, k (j - l)) ^ (1 - p⁻¹) * (∑ j ∈ S, k (j - l) * u j ^ p) ^ p⁻¹) ^ p :=
          Real.rpow_le_rpow hs0 h1 hp0.le
      _ = (∑ j ∈ S, k (j - l)) ^ (p - 1) * ∑ j ∈ S, k (j - l) * u j ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg hw _) (Real.rpow_nonneg hq0 _),
            ← Real.rpow_mul hw, ← Real.rpow_mul hq0, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
          congr 2
          field_simp
      _ ≤ κ ^ (p - 1) * ∑ j ∈ S, k (j - l) * u j ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw hw2 (by linarith)) hq0
  have hone := young_one hk S (fun j => u j ^ p)
  have hsum : Summable fun l => κ ^ (p - 1) * ∑ j ∈ S, k (j - l) * u j ^ p :=
    hone.summable.mul_left _
  have hnn : ∀ l, 0 ≤ (∑ j ∈ S, k (j - l) * u j) ^ p := fun l =>
    Real.rpow_nonneg (sum_nonneg fun j _ => mul_nonneg (hk0 _) (hu j)) _
  have hs : Summable fun l => (∑ j ∈ S, k (j - l) * u j) ^ p :=
    Summable.of_nonneg_of_le hnn hpt hsum
  refine ⟨hs, ?_⟩
  calc ∑' l, (∑ j ∈ S, k (j - l) * u j) ^ p
      ≤ ∑' l, κ ^ (p - 1) * ∑ j ∈ S, k (j - l) * u j ^ p := hs.tsum_le_tsum hpt hsum
    _ = κ ^ (p - 1) * (κ * ∑ j ∈ S, u j ^ p) := by rw [tsum_mul_left, hone.tsum_eq]
    _ = κ ^ p * ∑ j ∈ S, u j ^ p := by
        rw [← mul_assoc]
        congr 1
        rw [← Real.rpow_add_one' hκ (by linarith), sub_add_cancel]

theorem lp_norm_young {k : ℤ → ℝ} {κ : ℝ} (hk0 : ∀ m, 0 ≤ k m) (hk : HasSum k κ) {p : ℝ}
    (hp : 1 ≤ p) (S : Finset ℤ) {u : ℤ → ℝ} (hu : ∀ j, 0 ≤ u j) {F : ℤ → ℝ}
    (hF0 : ∀ l, 0 ≤ F l) (hF : ∀ l, F l ≤ ∑ j ∈ S, k (j - l) * u j) :
    Summable (fun l => F l ^ p) ∧
      (∑' l, F l ^ p) ^ (1 / p) ≤ κ * (∑ j ∈ S, u j ^ p) ^ (1 / p) := by
  have hκ : 0 ≤ κ := by simpa using hasSum_le (fun m => hk0 m) hasSum_zero hk
  obtain ⟨hs, hle⟩ := young_rpow hk0 hk hp S hu
  have hp0 : 0 < p := by linarith
  have hFs : Summable fun l => F l ^ p :=
    Summable.of_nonneg_of_le (fun l => Real.rpow_nonneg (hF0 l) _)
      (fun l => Real.rpow_le_rpow (hF0 l) (hF l) hp0.le) hs
  refine ⟨hFs, ?_⟩
  calc (∑' l, F l ^ p) ^ (1 / p) ≤ (∑' l, (∑ j ∈ S, k (j - l) * u j) ^ p) ^ (1 / p) :=
        tsum_rpow_le_of_le hp0 hF0 hF hs
    _ ≤ (κ ^ p * ∑ j ∈ S, u j ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (tsum_nonneg fun l => Real.rpow_nonneg
          (sum_nonneg fun j _ => mul_nonneg (hk0 _) (hu j)) _) hle (by positivity)
    _ = κ * (∑ j ∈ S, u j ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hκ _)
          (sum_nonneg fun j _ => Real.rpow_nonneg (hu j) _), ← Real.rpow_mul hκ,
          mul_one_div_cancel hp0.ne', Real.rpow_one]

theorem hasSum_geom_right {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (a : ℤ) :
    HasSum (fun m : ℤ => if a ≤ m then ρ ^ (m - a).toNat else 0) (1 - ρ)⁻¹ := by
  have hg : Function.Injective fun n : ℕ => a + (n : ℤ) := fun x y h => by simpa using h
  rw [← hg.hasSum_iff]
  · convert hasSum_geometric_of_lt_one h0 h1 using 1
    funext n
    simp
  · intro m hm
    have : ¬ a ≤ m := fun h => hm ⟨(m - a).toNat, by simp [Int.toNat_of_nonneg (sub_nonneg.2 h)]⟩
    simp [this]

theorem hasSum_geom_left {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (a : ℤ) :
    HasSum (fun m : ℤ => if m ≤ a then ρ ^ (a - m).toNat else 0) (1 - ρ)⁻¹ := by
  have hg : Function.Injective fun n : ℕ => a - (n : ℤ) := fun x y h => by simpa using h
  rw [← hg.hasSum_iff]
  · convert hasSum_geometric_of_lt_one h0 h1 using 1
    funext n
    simp
  · intro m hm
    have : ¬ m ≤ a := fun h => hm ⟨(a - m).toNat, by simp [Int.toNat_of_nonneg (sub_nonneg.2 h)]⟩
    simp [this]

theorem two_rpow_int_toNat {q : ℝ} {m a : ℤ} (h : a ≤ m) :
    ((2 : ℝ) ^ (-q)) ^ (m - a).toNat = (2 : ℝ) ^ (-q * ((m : ℝ) - a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 2
  have : ((m - a).toNat : ℤ) = m - a := Int.toNat_of_nonneg (sub_nonneg.2 h)
  exact_mod_cast this

theorem two_rpow_neg_lt_one {q : ℝ} (hq : 0 < q) : (2 : ℝ) ^ (-q) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem lp_sum_le_sum_lp {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 1 ≤ q) (S : Finset ℤ)
    (a : ι → ℤ → ℝ) (ha : ∀ i j, 0 ≤ a i j) :
    (∑ j ∈ S, (∑ i ∈ s, a i j) ^ q) ^ (1 / q) ≤ ∑ i ∈ s, (∑ j ∈ S, a i j ^ q) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hq0.ne', Real.zero_rpow (inv_pos.2 hq0).ne']
  | insert b s hb ih =>
    rw [sum_insert hb]
    simp_rw [sum_insert hb]
    calc (∑ j ∈ S, (a b j + ∑ i ∈ s, a i j) ^ q) ^ (1 / q)
        ≤ (∑ j ∈ S, a b j ^ q) ^ (1 / q) + (∑ j ∈ S, (∑ i ∈ s, a i j) ^ q) ^ (1 / q) :=
          Real.Lp_add_le_of_nonneg S hq (fun j _ => ha b j)
            (fun j _ => sum_nonneg fun i _ => ha i j)
      _ ≤ _ := by linarith

end Series

end B0206.Mixed
