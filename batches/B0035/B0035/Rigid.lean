module

public import B0035.TwoPoint
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n a : ℕ} [NeZero n]

theorem fV_add_eq (a : ℕ) (x δ : ZMod n) : fV n a (x + δ) = fZ n a ((x.val : ℤ) + lift n δ) := by
  rw [← fZ_cast]; congr 1; rw [Int.cast_add, cast_val, lift_cast]

theorem sum_abs_fV_shift (P : Params n a) (δ : ZMod n) :
    ∑ x : ZMod n, |fV n a (x + δ) - fV n a x| = 2 * min |lift n δ| a := by
  simp only [fV_add_eq]
  exact sum_abs_fZ_shift P (lift n δ) (two_mul_abs_lift_le δ)

theorem rowA_eq (P : Params n a) (i j : ZMod n) :
    ∑ k, |abar n a i k - abar n a j k| = 2 * truncDist n a i j := by
  have e : ∑ k, |abar n a i k - abar n a j k|
      = ∑ x : ZMod n, |fV n a (x + (i - j)) - fV n a x| :=
    Fintype.sum_equiv (Equiv.addLeft (j + 1)) _ _ fun k => by
      simp only [Equiv.coe_addLeft, abar]
      congr 3 <;> ring
  rw [e, sum_abs_fV_shift P]
  rfl

theorem rowB_eq (P : Params n a) (u v : ZMod n) :
    ∑ k, |bbar n a u k - bbar n a v k| = 2 * truncDist n a u v := by
  have e : ∑ k, |bbar n a u k - bbar n a v k|
      = ∑ x : ZMod n, |fV n a (x + (u - v)) - fV n a x| :=
    Fintype.sum_equiv (Equiv.addLeft v) _ _ fun k => by
      simp only [Equiv.coe_addLeft, bbar]
      congr 3; ring
  rw [e, sum_abs_fV_shift P]
  rfl

theorem sum_abs_aadj_sub_abar (i : ZMod n) :
    ∑ k, |aadj n a i k - abar n a i k| = |abar n a i i| := by
  have e : ∀ k, |aadj n a i k - abar n a i k| = if i = k then |abar n a i k| else 0 := by
    intro k
    unfold aadj
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left h, zero_sub, abs_neg]
    · rw [ite_eq_right h, ite_eq_right h, sub_self, abs_zero]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem sum_abs_badj_sub_bbar (u : ZMod n) :
    ∑ k, |badj n a u k - bbar n a u k| = |bbar n a u u| := by
  have e : ∀ k, |badj n a u k - bbar n a u k| = if u = k then |bbar n a u k| else 0 := by
    intro k
    unfold badj
    by_cases h : u = k
    · rw [ite_eq_left h, ite_eq_left h, zero_sub, abs_neg]
    · rw [ite_eq_right h, ite_eq_right h, sub_self, abs_zero]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem abs_fV_le_one (P : Params n a) (x : ZMod n) : |fV n a x| ≤ 1 := by
  rw [abs_of_nonneg (fV_nonneg P x)]; exact fV_le_one P x

omit [NeZero n] in
theorem abs_sum_abs_sub_le (F G F' G' : ZMod n → ℤ) [Fintype (ZMod n)] :
    |(∑ k, |F k - G k|) - (∑ k, |F' k - G' k|)| ≤ ∑ k, |F k - F' k| + ∑ k, |G k - G' k| := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show F k - G k - (F' k - G' k) = (F k - F' k) - (G k - G' k) by ring]
  exact abs_sub _ _

theorem abs_rowAadj_sub (P : Params n a) (i j : ZMod n) :
    |(∑ k, |aadj n a i k - aadj n a j k|) - 2 * truncDist n a i j| ≤ 2 := by
  rw [← rowA_eq P i j]
  refine (abs_sum_abs_sub_le _ _ _ _).trans ?_
  rw [sum_abs_aadj_sub_abar, sum_abs_aadj_sub_abar]
  have h1 := abs_fV_le_one P (i + i + 1)
  have h2 := abs_fV_le_one P (j + j + 1)
  unfold abar
  linarith

theorem abs_rowBadj_sub (P : Params n a) (u v : ZMod n) :
    |(∑ k, |badj n a u k - badj n a v k|) - 2 * truncDist n a u v| ≤ 2 := by
  rw [← rowB_eq P u v]
  refine (abs_sum_abs_sub_le _ _ _ _).trans ?_
  rw [sum_abs_badj_sub_bbar, sum_abs_badj_sub_bbar]
  have h1 := abs_fV_le_one P (u + u)
  have h2 := abs_fV_le_one P (v + v)
  unfold bbar
  linarith

section

variable (good : ZMod n → Prop) (y : ZMod n → ZMod n)

omit [NeZero n] in
theorem exists_good_along_ray (ℓ : ℕ) (hdens : ∀ s : ZMod n, ∃ k : ℕ, k < ℓ ∧ good (s + k))
    (x0 : ZMod n) {η : ℤ} (hη : η = 1 ∨ η = -1) (b : ℤ) :
    ∃ t : ℤ, b ≤ t ∧ t < b + ℓ ∧ good (x0 + ((η * t : ℤ) : ZMod n)) := by
  rcases hη with rfl | rfl
  · obtain ⟨k, hk, hg⟩ := hdens (x0 + (b : ZMod n))
    refine ⟨b + k, by omega, by omega, ?_⟩
    have e : x0 + ((1 * (b + k) : ℤ) : ZMod n) = x0 + (b : ZMod n) + (k : ZMod n) := by
      push_cast; ring
    rw [e]; exact hg
  · obtain ⟨k, hk, hg⟩ := hdens (x0 - ((b + ℓ - 1 : ℤ) : ZMod n))
    refine ⟨b + ℓ - 1 - k, by omega, by omega, ?_⟩
    have e : x0 + ((-1 * (b + ℓ - 1 - k) : ℤ) : ZMod n)
        = x0 - ((b + ℓ - 1 : ℤ) : ZMod n) + (k : ZMod n) := by
      push_cast; ring
    rw [e]; exact hg

variable {good y}

theorem image_dist_le_of_ref {a : ℕ} (han : 2 * a ≤ n)
    (hdist : ∀ x x', good x → good x' → |truncDist n a x x' - truncDist n a (y x) (y x')| ≤ 66)
    (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {z z' : ZMod n} (hz : good z) (hz' : good z')
    {δ0 R : ℤ} (hδ0 : 0 ≤ δ0) (ez : circDist n (y z) (isoF n c0 ε z) ≤ δ0)
    (ez' : circDist n (y z') (isoF n c0 ε z') ≤ δ0) (hs : 2 * (δ0 + 66) < circDist n z z')
    (hR : R + circDist n z z' + (δ0 + 66) < a) {x : ZMod n} (hx : good x)
    (hxz : circDist n x z ≤ R) :
    circDist n (y x) (isoF n c0 ε x) ≤ δ0 + 66 := by
  have key : ∀ w, good w → circDist n (y w) (isoF n c0 ε w) ≤ δ0 →
      |truncDist n a (y x) (isoF n c0 ε w) - truncDist n a (isoF n c0 ε x) (isoF n c0 ε w)|
        ≤ δ0 + 66 := by
    intro w hw ew
    rw [truncDist_isoF c0 hε]
    have h1 := abs_truncDist_sub_right (a := a) (isoF n c0 ε w) (y w) (y x)
    have h2 := hdist x w hx hw
    rw [circDist_comm] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact circDist_le_of_two_refs han (isoF n c0 ε z) (isoF n c0 ε z') (y x) (isoF n c0 ε x)
    (δ0 + 66) R (by linarith) (by rw [circDist_isoF c0 hε]; exact hxz) (key z hz ez)
    (key z' hz' ez')
    (by rw [circDist_isoF c0 hε]; exact hs) (by rw [circDist_isoF c0 hε]; exact hR)

theorem abs_sign_mul {η : ℤ} (hη : η = 1 ∨ η = -1) (t : ℤ) : |η * t| = |t| := by
  rw [abs_mul]; rcases hη with rfl | rfl <;> simp

theorem circDist_ray (x0 : ZMod n) {η : ℤ} (hη : η = 1 ∨ η = -1) (t t' : ℤ) (h : 2 * |t - t'| ≤ n) :
    circDist n (x0 + ((η * t : ℤ) : ZMod n)) (x0 + ((η * t' : ℤ) : ZMod n)) = |t - t'| := by
  rw [circDist_off x0 (η * t) (η * t') (by rw [← mul_sub, abs_sign_mul hη]; exact h), ← mul_sub,
    abs_sign_mul hη]

theorem circDist_ray0 (x0 : ZMod n) {η : ℤ} (hη : η = 1 ∨ η = -1) (t : ℤ) (h : 2 * |t| ≤ n) :
    circDist n (x0 + ((η * t : ℤ) : ZMod n)) x0 = |t| := by
  rw [circDist_off_zero x0 (η * t) (by rw [abs_sign_mul hη]; exact h), abs_sign_mul hη]

theorem image_dist_le_along_ray {a : ℕ} (han : 2 * a ≤ n) (ℓ : ℕ)
    (hdens : ∀ s : ZMod n, ∃ k : ℕ, k < ℓ ∧ good (s + k))
    (hdist : ∀ x x', good x → good x' → |truncDist n a x x' - truncDist n a (y x) (y x')| ≤ 66)
    (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x0 : ZMod n) {η : ℤ} (hη : η = 1 ∨ η = -1)
    {δ0 lo hi b R sS : ℤ} (hδ0 : 0 ≤ δ0)
    (hcov : ∀ t, lo ≤ t → t ≤ hi → good (x0 + ((η * t : ℤ) : ZMod n)) →
      circDist n (y (x0 + ((η * t : ℤ) : ZMod n))) (isoF n c0 ε (x0 + ((η * t : ℤ) : ZMod n))) ≤ δ0)
    (hb1 : lo + sS + ℓ - 1 ≤ b) (hb2 : b + ℓ - 1 ≤ hi) (hs : 2 * (δ0 + 66) < sS)
    (hR : R + (sS + ℓ - 1) + (δ0 + 66) < a) :
    ∀ t, b + ℓ - 1 - R ≤ t → t ≤ b + R → good (x0 + ((η * t : ℤ) : ZMod n)) →
      circDist n (y (x0 + ((η * t : ℤ) : ZMod n))) (isoF n c0 ε (x0 + ((η * t : ℤ) : ZMod n)))
        ≤ δ0 + 66 := by
  intro t ht1 ht2 hgt
  obtain ⟨tz, htz1, htz2, hz⟩ := exists_good_along_ray good ℓ hdens x0 hη b
  obtain ⟨tz', htz'1, htz'2, hz'⟩ := exists_good_along_ray good ℓ hdens x0 hη (tz - sS - ℓ + 1)
  have ez := hcov tz (by linarith) (by linarith) hz
  have ez' := hcov tz' (by linarith) (by linarith) hz'
  have hzz : circDist n (x0 + ((η * tz : ℤ) : ZMod n)) (x0 + ((η * tz' : ℤ) : ZMod n))
      = tz - tz' := by
    rw [circDist_ray x0 hη tz tz' (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
  have hxz : circDist n (x0 + ((η * t : ℤ) : ZMod n)) (x0 + ((η * tz : ℤ) : ZMod n)) ≤ R := by
    have hle : |t - tz| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [circDist_ray x0 hη t tz (by linarith)]
    exact hle
  exact image_dist_le_of_ref han hdist c0 hε hz hz' hδ0 ez ez' (by rw [hzz]; linarith)
    (by rw [hzz]; linarith) hgt hxz

theorem exists_near_isometry (P : Params n a) (hn : 2 ^ 16 ≤ n)
    (hdens : ∀ s : ZMod n, ∃ k : ℕ, k < n / 32 + 1 ∧ good (s + k))
    (hdist : ∀ x x', good x → good x' → |truncDist n a x x' - truncDist n a (y x) (y x')| ≤ 66) :
    ∃ c0 : ZMod n, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ x, good x → circDist n (y x) (isoF n c0 ε x) ≤ 264 := by
  have han := P.two_a
  have h3a := P.three_a
  have hn' : 65536 ≤ n := by simpa using hn
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ((n / 5 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨sS, hsS⟩ : ∃ s : ℤ, s = ((n / 24 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨k0, -, hx0⟩ := hdens 0
  set x0 : ZMod n := 0 + (k0 : ZMod n) with hx0def
  obtain ⟨s1, hs11, hs12, hx1⟩ := exists_good_along_ray good (n / 32 + 1) hdens x0 (Or.inl rfl) sS
  set x1 := x0 + ((1 * s1 : ℤ) : ZMod n) with hx1def
  have hs1 : 2 * |s1| ≤ n := by rw [abs_of_nonneg (by omega)]; omega
  have d10 : circDist n x1 x0 = s1 := by
    rw [hx1def, circDist_ray0 x0 (Or.inl rfl) s1 hs1, abs_of_nonneg (by omega)]
  have m01 : truncDist n a x0 x1 = s1 := by
    unfold truncDist; rw [circDist_comm, d10]; exact min_eq_left (by omega)
  have h01 := hdist x0 x1 hx0 hx1
  rw [m01] at h01
  obtain ⟨h011, h012⟩ := abs_le.mp h01
  have hdy : circDist n (y x0) (y x1) = truncDist n a (y x0) (y x1) := by
    unfold truncDist at h011 h012 ⊢
    rcases min_cases (circDist n (y x0) (y x1)) (a : ℤ) with ⟨e, _⟩ | ⟨e, he⟩
    · rw [e]
    · rw [e] at h011 h012; omega
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = lift n (y x1 - y x0) := ⟨_, rfl⟩
  have hDabs : |D| = circDist n (y x0) (y x1) := by rw [hD, circDist_comm]; rfl
  have cD : (D : ZMod n) = y x1 - y x0 := by rw [hD, lift_cast]
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℤ, ε = if 0 ≤ D then 1 else -1 := ⟨_, rfl⟩
  have hε : ε = 1 ∨ ε = -1 := by rw [hεdef]; split_ifs <;> simp
  have hDε : D = ε * circDist n (y x0) (y x1) := by
    rw [← hDabs, hεdef]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  set c0 : ZMod n := y x0 - (ε : ZMod n) * x0 with hc0
  have e0 : circDist n (y x0) (isoF n c0 ε x0) ≤ 66 := by
    have : isoF n c0 ε x0 = y x0 := by rw [isoF, hc0]; ring
    rw [this, circDist_self]; norm_num
  have e1 : circDist n (y x1) (isoF n c0 ε x1) ≤ 66 := by
    have hy1 : y x1 = y x0 + ((ε * circDist n (y x0) (y x1) : ℤ) : ZMod n) := by
      rw [← hDε, cD]; ring
    have hτ1 : isoF n c0 ε x1 = y x0 + ((ε * s1 : ℤ) : ZMod n) := by
      rw [isoF, hc0, hx1def]; push_cast; ring
    have hdd : |circDist n (y x0) (y x1) - s1| ≤ 66 := by
      rw [hdy]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsub : |ε * circDist n (y x0) (y x1) - ε * s1| = |circDist n (y x0) (y x1) - s1| := by
      rw [← mul_sub, abs_sign_mul hε]
    rw [hy1, hτ1, circDist_off (y x0) _ _ (by rw [hsub]; linarith), hsub]
    exact hdd
  have cov1 : ∀ η : ℤ, (η = 1 ∨ η = -1) → ∀ t, -R ≤ t → t ≤ R →
      good (x0 + ((η * t : ℤ) : ZMod n)) →
      circDist n (y (x0 + ((η * t : ℤ) : ZMod n))) (isoF n c0 ε (x0 + ((η * t : ℤ) : ZMod n)))
        ≤ 66 + 66 := by
    intro η hη t ht1 ht2 hgt
    have h01' : circDist n x0 x1 = s1 := by rw [circDist_comm, d10]
    refine image_dist_le_of_ref han hdist c0 hε hx0 hx1 (R := R) (by norm_num) e0 e1
      (by rw [h01']; omega) (by rw [h01']; omega) hgt ?_
    have hle : |t| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [circDist_ray0 x0 hη t (by omega)]
    exact hle
  have cov3 : ∀ η : ℤ, (η = 1 ∨ η = -1) → ∀ t, R - ((n / 32 + 1 : ℕ) : ℤ) + 1 ≤ t →
      t ≤ 3 * R - 2 * ((n / 32 + 1 : ℕ) : ℤ) + 2 → good (x0 + ((η * t : ℤ) : ZMod n)) →
      circDist n (y (x0 + ((η * t : ℤ) : ZMod n))) (isoF n c0 ε (x0 + ((η * t : ℤ) : ZMod n)))
        ≤ 66 + 66 + 66 + 66 := by
    intro η hη
    have cov2 := image_dist_le_along_ray han (n / 32 + 1) hdens hdist c0 hε x0 hη (δ0 := 66 + 66)
      (lo := -R) (hi := R) (b := R - ((n / 32 + 1 : ℕ) : ℤ) + 1) (R := R) (sS := sS) (by norm_num)
      (cov1 η hη) (by omega) (by omega) (by omega) (by omega)
    have cov3' := image_dist_le_along_ray han (n / 32 + 1) hdens hdist c0 hε x0 hη
      (δ0 := 66 + 66 + 66)
      (lo := R - ((n / 32 + 1 : ℕ) : ℤ) + 1 + ((n / 32 + 1 : ℕ) : ℤ) - 1 - R)
      (hi := R - ((n / 32 + 1 : ℕ) : ℤ) + 1 + R)
      (b := 2 * R - 2 * ((n / 32 + 1 : ℕ) : ℤ) + 2) (R := R) (sS := sS) (by norm_num)
      cov2 (by omega) (by omega) (by omega) (by omega)
    intro t ht1 ht2 hgt
    exact cov3' t (by omega) (by omega) hgt
  refine ⟨c0, ε, hε, fun x hx => ?_⟩
  obtain ⟨s, rfl, hs⟩ := exists_off x0 x
  by_cases hsR : |s| ≤ R
  · have h := cov1 1 (Or.inl rfl) s (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])
      (by rwa [one_mul])
    rw [one_mul] at h
    linarith
  · rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs hsR
      have h := cov3 1 (Or.inl rfl) s (by omega) (by omega) (by rwa [one_mul])
      rw [one_mul] at h
      linarith
    · rw [abs_of_neg h0] at hs hsR
      have h := cov3 (-1) (Or.inr rfl) (-s) (by omega) (by omega)
        (by rwa [neg_one_mul, neg_neg])
      rw [neg_one_mul, neg_neg] at h
      linarith

theorem min_dist_le_of_near_isometry (P : Params n a) (hn : 2 ^ 16 ≤ n)
    (hdens : ∀ s : ZMod n, ∃ k : ℕ, k < n / 32 + 1 ∧ good (s + k))
    (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hτ : ∀ z, good z → circDist n (y z) (isoF n c0 ε z) ≤ 264)
    (i u : ZMod n) (E : ℤ)
    (hE : ∀ z, good z → 2 * (truncDist n a u (y z) - truncDist n a i z) ≤ E) :
    2 * min (circDist n u (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) ≤ E + 528 := by
  have han := P.two_a
  have h3a := P.three_a
  have hn' : 65536 ≤ n := by simpa using hn
  set v := isoF n c0 ε i with hv
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = lift n (v - u) := ⟨_, rfl⟩
  have cw : (w : ZMod n) = v - u := by rw [hw, lift_cast]
  have hduv : circDist n u v = |w| := by rw [hw, circDist_comm]; rfl
  have hwn : 2 * |w| ≤ n := by rw [hw]; exact two_mul_abs_lift_le _
  have hw0 := abs_nonneg w
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℤ, γ = if 0 ≤ w then 1 else -1 := ⟨_, rfl⟩
  have hγ : γ = 1 ∨ γ = -1 := by rw [hγdef]; split_ifs <;> simp
  have hwγ : w = γ * |w| := by
    rw [hγdef]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hη : ε * γ = 1 ∨ ε * γ = -1 := by
    rcases hε with rfl | rfl <;> rcases hγ with rfl | rfl <;> simp
  obtain ⟨t, ht0, ht1, hz⟩ :=
    exists_good_along_ray good (n / 32 + 1) hdens ((ε : ZMod n) * (v - c0)) hη 0
  set z := (ε : ZMod n) * (v - c0) + ((ε * γ * t : ℤ) : ZMod n) with hz_def
  have hτz : isoF n c0 ε z = v + ((γ * t : ℤ) : ZMod n) := by
    rw [hz_def, isoF]
    push_cast
    have := cast_eps_sq (n := n) hε
    linear_combination (v - c0 + (γ : ZMod n) * (t : ZMod n)) * this
  have dvz : circDist n v (isoF n c0 ε z) = t := by
    rw [hτz, circDist_comm,
      circDist_off_zero v (γ * t) (by rw [abs_sign_mul hγ, abs_of_nonneg ht0]; omega),
      abs_sign_mul hγ, abs_of_nonneg ht0]
  have mvz : truncDist n a v (isoF n c0 ε z) = t := by
    unfold truncDist; rw [dvz]; exact min_eq_left (by omega)
  have huz : isoF n c0 ε z - u = ((γ * (|w| + t) : ℤ) : ZMod n) := by
    rw [hτz]
    have h1 : v - u = ((γ * |w| : ℤ) : ZMod n) := by rw [← hwγ, cw]
    rw [show v + ((γ * t : ℤ) : ZMod n) - u = (v - u) + ((γ * t : ℤ) : ZMod n) by ring, h1]
    push_cast; ring
  have hmin : min |w| ((a : ℤ) - 2 * (n / 12 : ℕ)) ≤ truncDist n a u (isoF n c0 ε z) - t := by
    by_cases hc : 2 * (|w| + t) ≤ n
    · have duz : circDist n (isoF n c0 ε z) u = |w| + t := by
        rw [circDist_eq_of_cast _ _ (γ * (|w| + t)) huz.symm
          (by rw [abs_sign_mul hγ, abs_of_nonneg (show 0 ≤ |w| + t by omega)]; exact hc),
          abs_sign_mul hγ, abs_of_nonneg (show 0 ≤ |w| + t by omega)]
      unfold truncDist
      rw [circDist_comm, duz]
      omega
    · have hc' : ((γ * (|w| + t - n) : ℤ) : ZMod n) = isoF n c0 ε z - u := by
        rw [huz]; push_cast; rw [ZMod.natCast_self]; ring
      have duz : circDist n (isoF n c0 ε z) u = n - (|w| + t) := by
        rw [circDist_eq_of_cast _ _ _ hc'
          (by rw [abs_sign_mul hγ, abs_of_neg (show |w| + t - n < 0 by omega)]; omega),
          abs_sign_mul hγ, abs_of_neg (show |w| + t - n < 0 by omega)]
        ring
      unfold truncDist
      rw [circDist_comm, duz]
      omega
  have hlip : truncDist n a u (isoF n c0 ε z) ≤ truncDist n a u (y z) + 264 := by
    have h1 := abs_truncDist_sub_right (a := a) (isoF n c0 ε z) (y z) u
    have h2 := hτ z hz
    rw [circDist_comm] at h2
    rw [abs_le] at h1
    linarith [h1.2]
  have hiso : truncDist n a v (isoF n c0 ε z) = truncDist n a i z := by
    rw [hv, truncDist_isoF c0 hε]
  have hEz := hE z hz
  rw [hduv]
  linarith

end

end B0035
