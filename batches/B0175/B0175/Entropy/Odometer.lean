module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.Ultra.Basic

@[expose] public section

namespace B0175

section Digits

variable (b : ℕ)

open Classical in
noncomputable def digitValuation (x : ℕ) : ℕ :=
  if h : ∃ k, x / b ^ k % b ≠ 0 then Nat.find h else 0

open Classical in
noncomputable def firstDigit (x : ℕ) : ℕ :=
  if h : ∃ k, x / b ^ k % b ≠ 0 then x / b ^ Nat.find h % b else 1

variable {b}

theorem mod_pow_eq_zero_iff (hb : 0 < b) (x k : ℕ) :
    x % b ^ k = 0 ↔ ∀ i < k, x / b ^ i % b = 0 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ]
    have hpos : 0 < b ^ k := pow_pos hb k
    constructor
    · intro h i hi
      obtain ⟨h1, h2⟩ := add_eq_zero.1 h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact (ih.1 h1) i hi
      · exact (mul_eq_zero.1 h2).resolve_left hpos.ne'
    · intro h
      rw [ih.2 fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k), mul_zero,
        add_zero]

theorem mod_pow_div_pow_mod {x k i : ℕ} (hi : i < k) :
    x % b ^ k / b ^ i % b = x / b ^ i % b := by
  have e : b ^ k = b ^ i * b ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [e, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self b (Nat.sub_ne_zero_of_lt hi))]

theorem mod_pow_eq_of_digits {x y : ℕ} (k : ℕ)
    (h : ∀ i < k, x / b ^ i % b = y / b ^ i % b) : x % b ^ k = y % b ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

theorem div_pow_mod_eq_zero_of_le (hb : 0 < b) {x k i : ℕ} (hx : x < b ^ k) (hi : k ≤ i) :
    x / b ^ i % b = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right hb hi)), Nat.zero_mod]

theorem firstDigit_eq_of_digits {x y k : ℕ} (hxy : ∀ i < k, x / b ^ i % b = y / b ^ i % b)
    (hx : ∃ i < k, x / b ^ i % b ≠ 0) :
    digitValuation b x = digitValuation b y ∧ firstDigit b x = firstDigit b y := by
  obtain ⟨i, hik, hi⟩ := hx
  have h1 : ∃ k, x / b ^ k % b ≠ 0 := ⟨i, hi⟩
  have hi' : y / b ^ i % b ≠ 0 := by rwa [← hxy i hik]
  have h2 : ∃ k, y / b ^ k % b ≠ 0 := ⟨i, hi'⟩
  have hle : Nat.find h1 ≤ i := Nat.find_min' h1 hi
  have hle2 : Nat.find h2 ≤ i := Nat.find_min' h2 hi'
  have e : Nat.find h1 = Nat.find h2 := by
    apply le_antisymm
    · apply Nat.find_min' h1
      rw [hxy _ (lt_of_le_of_lt hle2 hik)]
      exact Nat.find_spec h2
    · apply Nat.find_min' h2
      rw [← hxy _ (lt_of_le_of_lt hle hik)]
      exact Nat.find_spec h1
  refine ⟨?_, ?_⟩
  · simp only [digitValuation, dite_eq_left h1, dite_eq_left h2, e]
  · simp only [firstDigit, dite_eq_left h1, dite_eq_left h2, e]
    exact hxy _ (lt_of_le_of_lt hle2 hik)

theorem exists_digit_ne_zero (hb : 0 < b) {x k : ℕ} (h : x % b ^ k ≠ 0) :
    ∃ i < k, x / b ^ i % b ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h ((mod_pow_eq_zero_iff hb x k).2 hc)

theorem firstDigit_mod_pow (hb : 0 < b) {x k : ℕ} (h : x % b ^ k ≠ 0) :
    digitValuation b (x % b ^ k) = digitValuation b x ∧
      firstDigit b (x % b ^ k) = firstDigit b x := by
  obtain ⟨i, hik, hi⟩ := exists_digit_ne_zero hb h
  exact firstDigit_eq_of_digits (fun i hi => mod_pow_div_pow_mod hi)
    ⟨i, hik, by rwa [mod_pow_div_pow_mod hik]⟩

theorem digitValuation_lt (hb : 0 < b) {x k : ℕ} (h : x % b ^ k ≠ 0) : digitValuation b x < k := by
  obtain ⟨i, hik, hi⟩ := exists_digit_ne_zero hb h
  have h1 : ∃ k, x / b ^ k % b ≠ 0 := ⟨i, hi⟩
  simp only [digitValuation, dite_eq_left h1]
  exact lt_of_le_of_lt (Nat.find_min' h1 hi) hik

theorem mod_pow_digitValuation (hb : 0 < b) {x k : ℕ} (h : x % b ^ k ≠ 0) :
    x % b ^ (digitValuation b x + 1) = b ^ digitValuation b x * firstDigit b x ∧
      firstDigit b x ≠ 0 := by
  obtain ⟨i, hik, hi⟩ := exists_digit_ne_zero hb h
  have h1 : ∃ k, x / b ^ k % b ≠ 0 := ⟨i, hi⟩
  simp only [digitValuation, firstDigit, dite_eq_left h1]
  refine ⟨?_, Nat.find_spec h1⟩
  rw [Nat.mod_pow_succ, (mod_pow_eq_zero_iff hb x _).2 fun j hj => not_not.1 (Nat.find_min h1 hj),
    zero_add]

theorem firstDigit_pow_mul (hb : 1 < b) {a y : ℕ} (hy : y % b ≠ 0) :
    digitValuation b (b ^ a * y) = a ∧ firstDigit b (b ^ a * y) = y % b := by
  have hb0 : 0 < b := by omega
  have h0 : ∀ i < a, b ^ a * y / b ^ i % b = 0 := by
    intro i hi
    rw [show b ^ a = b ^ i * b ^ (a - i) by rw [← pow_add, Nat.add_sub_cancel' hi.le],
      mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hb0 i)]
    exact Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.sub_ne_zero_of_lt hi)) y)
  have ha : b ^ a * y / b ^ a % b = y % b := by
    rw [Nat.mul_div_cancel_left _ (pow_pos hb0 a)]
  have h1 : ∃ k, b ^ a * y / b ^ k % b ≠ 0 := ⟨a, by rw [ha]; exact hy⟩
  have e : Nat.find h1 = a := (Nat.find_eq_iff h1).2
    ⟨by rw [ha]; exact hy, fun i hi => not_not.2 (h0 i hi)⟩
  refine ⟨?_, ?_⟩
  · simp only [digitValuation, dite_eq_left h1, e]
  · simp only [firstDigit, dite_eq_left h1, e, ha]

theorem firstDigit_lt (hb : 1 < b) (x : ℕ) : firstDigit b x < b := by
  unfold firstDigit
  split_ifs with h
  · exact Nat.mod_lt _ (by omega)
  · exact hb

theorem firstDigit_ne_zero (x : ℕ) : firstDigit b x ≠ 0 := by
  unfold firstDigit
  split_ifs with h
  · exact Nat.find_spec h
  · exact one_ne_zero

theorem add_mod_ne_of_mod_ne {u u' e : ℕ} (h : u % b ≠ u' % b) : (u + e) % b ≠ (u' + e) % b :=
  fun h' => h (Nat.ModEq.add_right_cancel' e h')

theorem exists_add_mod_ne_zero (hb : 3 ≤ b) (D D' : ℕ) :
    ∃ c < 3, (D + c) % b ≠ 0 ∧ (D' + c) % b ≠ 0 := by
  have key : ∀ {E c c' : ℕ}, c < c' → c' < 3 → (E + c) % b = 0 → (E + c') % b ≠ 0 := by
    intro E c c' hcc' hc' h h'
    have h1 : c % b = c' % b := Nat.ModEq.add_left_cancel' E (h.trans h'.symm)
    rw [Nat.mod_eq_of_lt (show c < b by omega), Nat.mod_eq_of_lt (show c' < b by omega)] at h1
    omega
  by_contra hc
  push Not at hc
  have h0 := hc 0 (by norm_num)
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  by_cases a0 : (D + 0) % b = 0 <;> by_cases a1 : (D + 1) % b = 0 <;>
    by_cases a2 : (D + 2) % b = 0
  all_goals first
    | exact key (by norm_num) (by norm_num) a0 a1
    | exact key (by norm_num) (by norm_num) a0 a2
    | exact key (by norm_num) (by norm_num) a1 a2
    | exact key (by norm_num) (by norm_num) (h0 a0) (h1 a1)
    | exact key (by norm_num) (by norm_num) (h0 a0) (h2 a2)
    | exact key (by norm_num) (by norm_num) (h1 a1) (h2 a2)

end Digits

section Phase

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def phaseResidue (J : ℕ) (z : PadicInt p) : ℕ :=
  (PadicInt.toZModPow (2 * J) z).val

instance neZero_pow_two_mul (J : ℕ) : NeZero (p ^ (2 * J)) :=
  ⟨pow_ne_zero _ hp.out.ne_zero⟩

variable {p}

omit hp in
theorem pow_two_mul_eq (J : ℕ) : p ^ (2 * J) = (p ^ 2) ^ J := pow_mul p 2 J

theorem one_lt_sq_prime : 1 < p ^ 2 := by
  have := hp.out.two_le
  nlinarith

theorem three_le_sq_prime : 3 ≤ p ^ 2 := by
  have := hp.out.two_le
  nlinarith

theorem phaseResidue_lt (J : ℕ) (z : PadicInt p) : phaseResidue p J z < (p ^ 2) ^ J := by
  rw [← pow_two_mul_eq]
  exact ZMod.val_lt _

theorem phaseResidue_zero (J : ℕ) : phaseResidue p J 0 = 0 := by
  simp [phaseResidue]

theorem phaseResidue_add_natCast (J : ℕ) (z : PadicInt p) (n : ℕ) :
    phaseResidue p J (z + n) = (phaseResidue p J z + n) % (p ^ 2) ^ J := by
  rw [← pow_two_mul_eq]
  simp only [phaseResidue, map_add, map_natCast]
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

theorem phaseResidue_mod {J J' : ℕ} (h : J' ≤ J) (z : PadicInt p) :
    phaseResidue p J z % (p ^ 2) ^ J' = phaseResidue p J' z := by
  rw [← pow_two_mul_eq]
  unfold phaseResidue
  rw [← PadicInt.cast_toZModPow (2 * J') (2 * J) (by omega) z, ZMod.cast_eq_val,
    ZMod.val_natCast]

theorem phaseResidue_eq_iff (J : ℕ) (y z : PadicInt p) :
    phaseResidue p J y = phaseResidue p J z ↔
      y - z ∈ Ideal.span {(p : PadicInt p) ^ (2 * J)} := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (ZMod.val_injective _).eq_iff

theorem isOpen_setOf_phaseResidue_eq (J : ℕ) (z : PadicInt p) :
    IsOpen {y : PadicInt p | phaseResidue p J y = phaseResidue p J z} := by
  have e : {y : PadicInt p | phaseResidue p J y = phaseResidue p J z} =
      Metric.closedBall z ((p : ℝ) ^ (-((2 * J : ℕ) : ℤ))) := by
    ext y
    rw [Set.mem_ofPred_eq, phaseResidue_eq_iff, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      Metric.mem_closedBall, dist_eq_norm]
  rw [e]
  exact IsUltrametricDist.isOpen_closedBall z
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))

theorem eq_zero_of_forall_phaseResidue {z : PadicInt p} (h : ∀ J, phaseResidue p J z = 0) :
    z = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [← PadicInt.cast_toZModPow n (2 * n) (by omega) z,
    (ZMod.val_eq_zero _).1 (h n), map_zero, ZMod.cast_zero]

theorem ne_zero_of_phaseResidue_ne_zero {z : PadicInt p} {J : ℕ} (h : phaseResidue p J z ≠ 0) :
    z ≠ 0 := by
  rintro rfl
  exact h (phaseResidue_zero J)

variable (p)

open Classical in
noncomputable def markerDigit (z : PadicInt p) : ℕ :=
  if h : ∃ J, phaseResidue p J z ≠ 0 then firstDigit (p ^ 2) (phaseResidue p (Nat.find h) z)
  else 1

variable {p}

theorem markerDigit_eq {z : PadicInt p} {J : ℕ} (h : phaseResidue p J z ≠ 0) :
    markerDigit p z = firstDigit (p ^ 2) (phaseResidue p J z) := by
  have h1 : ∃ J, phaseResidue p J z ≠ 0 := ⟨J, h⟩
  have hle : Nat.find h1 ≤ J := Nat.find_min' h1 h
  have hm := phaseResidue_mod hle z
  simp only [markerDigit, dite_eq_left h1]
  rw [← hm]
  have hne : phaseResidue p J z % (p ^ 2) ^ Nat.find h1 ≠ 0 := by
    rw [hm]
    exact Nat.find_spec h1
  exact (firstDigit_mod_pow (lt_trans zero_lt_one one_lt_sq_prime) hne).2

theorem markerDigit_lt (z : PadicInt p) : markerDigit p z < p ^ 2 := by
  unfold markerDigit
  split_ifs with h
  · exact firstDigit_lt one_lt_sq_prime _
  · exact one_lt_sq_prime

theorem markerDigit_ne_zero (z : PadicInt p) : markerDigit p z ≠ 0 := by
  unfold markerDigit
  split_ifs with h
  · exact firstDigit_ne_zero _
  · exact one_ne_zero

def IsLegal (z : PadicInt p) (t : ℤ → ℕ) : Prop :=
  ∀ n : ℤ, z + (n : PadicInt p) ≠ 0 → t n = markerDigit p (z + (n : PadicInt p))

theorem isLegal_markerDigit (z : PadicInt p) :
    IsLegal z fun n => markerDigit p (z + (n : PadicInt p)) :=
  fun _ _ => rfl

theorem IsLegal.shift {z : PadicInt p} {t : ℤ → ℕ} (ht : IsLegal z t) (m : ℤ) :
    IsLegal (z + (m : PadicInt p)) fun n => t (m + n) := by
  intro n hn
  rw [add_assoc, ← Int.cast_add] at hn ⊢
  exact ht (m + n) hn

theorem markerDigit_add_of_residue {z : PadicInt p} {J x : ℕ}
    (hx : phaseResidue p J z = x) {n : ℕ} (hxn : (x + n) % (p ^ 2) ^ J ≠ 0) :
    z + (n : PadicInt p) ≠ 0 ∧
      markerDigit p (z + (n : PadicInt p)) = firstDigit (p ^ 2) ((x + n) % (p ^ 2) ^ J) := by
  have h : phaseResidue p J (z + n) = (x + n) % (p ^ 2) ^ J := by
    rw [phaseResidue_add_natCast, hx]
  refine ⟨ne_zero_of_phaseResidue_ne_zero (h ▸ hxn), ?_⟩
  rw [markerDigit_eq (h ▸ hxn), h]

theorem phaseResidue_eq_of_isLegal {z z' : PadicInt p} {t t' : ℤ → ℕ} (ht : IsLegal z t)
    (ht' : IsLegal z' t') (J : ℕ) (h : ∀ n : ℕ, n < (p ^ 2) ^ J → t n = t' n) :
    phaseResidue p J z = phaseResidue p J z' := by
  set b := p ^ 2 with hb_def
  have hb1 : 1 < b := one_lt_sq_prime
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  have hb3 : 3 ≤ b := three_le_sq_prime
  set x := phaseResidue p J z with hx_def
  set x' := phaseResidue p J z' with hx'_def
  have hx : x < b ^ J := phaseResidue_lt J z
  have hx' : x' < b ^ J := phaseResidue_lt J z'
  by_contra hne
  have hex : ∃ i, x / b ^ i % b ≠ x' / b ^ i % b := by
    by_contra hc
    push Not at hc
    apply hne
    rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hx']
    exact mod_pow_eq_of_digits J fun i _ => hc i
  set a := Nat.find hex with ha_def
  have hda : x / b ^ a % b ≠ x' / b ^ a % b := Nat.find_spec hex
  have hlow : x % b ^ a = x' % b ^ a :=
    mod_pow_eq_of_digits a fun i hi => not_not.1 (Nat.find_min hex hi)
  have haJ : a < J := by
    by_contra hc
    push Not at hc
    exact hda (by rw [div_pow_mod_eq_zero_of_le hb0 hx hc, div_pow_mod_eq_zero_of_le hb0 hx' hc])
  have hba : 0 < b ^ a := pow_pos hb0 a
  set r := x % b ^ a with hr_def
  have hr : r < b ^ a := Nat.mod_lt _ hba
  set n₀ := (b ^ a - r) % b ^ a with hn₀_def
  have hn₀ : n₀ < b ^ a := Nat.mod_lt _ hba
  have hrn : (r + n₀) % b ^ a = 0 := by
    rw [hn₀_def, Nat.add_mod_mod, Nat.add_sub_cancel' hr.le, Nat.mod_self]
  set e := (r + n₀) / b ^ a with he_def
  have hre : r + n₀ = b ^ a * e := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrn)).symm
  have hxd := Nat.mod_add_div x (b ^ a)
  have hxd' := Nat.mod_add_div x' (b ^ a)
  rw [← hr_def] at hxd
  rw [← hlow] at hxd'
  have hQ : x + n₀ = b ^ a * (x / b ^ a + e) := by
    rw [mul_add, ← hre]
    linarith
  have hQ' : x' + n₀ = b ^ a * (x' / b ^ a + e) := by
    rw [mul_add, ← hre]
    linarith
  have hD : (x / b ^ a + e) % b ≠ (x' / b ^ a + e) % b := add_mod_ne_of_mod_ne hda
  obtain ⟨c, hc3, hc1, hc2⟩ := exists_add_mod_ne_zero hb3 ((x / b ^ a + e) % b)
    ((x' / b ^ a + e) % b)
  rw [Nat.mod_add_mod] at hc1 hc2
  set n := n₀ + c * b ^ a with hn_def
  have hnb : n < b ^ (a + 1) := by
    have h1 : n < (1 + c) * b ^ a := by
      rw [hn_def, add_mul, one_mul]
      linarith
    have h2 : (1 + c) * b ^ a ≤ b * b ^ a := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ, mul_comm (b ^ a) b]
    linarith
  have hnJ : n < b ^ J := lt_of_lt_of_le hnb (Nat.pow_le_pow_right hb0 haJ)
  have hxn : x + n = b ^ a * (x / b ^ a + e + c) := by
    rw [hn_def, ← add_assoc, hQ]
    ring
  have hxn' : x' + n = b ^ a * (x' / b ^ a + e + c) := by
    rw [hn_def, ← add_assoc, hQ']
    ring
  have hdvd : b ^ (a + 1) ∣ b ^ J := pow_dvd_pow b haJ
  have hmod : ∀ {y : ℕ}, (b ^ a * y) % b ^ (a + 1) = b ^ a * (y % b) := by
    intro y
    rw [pow_succ, Nat.mul_mod_mul_left]
  have hne1 : (x + n) % b ^ J ≠ 0 := by
    intro h0
    have h1 := congrArg (· % b ^ (a + 1)) h0
    simp only [Nat.mod_mod_of_dvd _ hdvd, Nat.zero_mod] at h1
    rw [hxn, hmod] at h1
    exact hc1 ((mul_eq_zero.1 h1).resolve_left hba.ne')
  have hne1' : (x' + n) % b ^ J ≠ 0 := by
    intro h0
    have h1 := congrArg (· % b ^ (a + 1)) h0
    simp only [Nat.mod_mod_of_dvd _ hdvd, Nat.zero_mod] at h1
    rw [hxn', hmod] at h1
    exact hc2 ((mul_eq_zero.1 h1).resolve_left hba.ne')
  obtain ⟨hz, hd⟩ := markerDigit_add_of_residue hx_def.symm hne1
  obtain ⟨hz', hd'⟩ := markerDigit_add_of_residue hx'_def.symm hne1'
  have ht1 : t n = (x / b ^ a + e + c) % b := by
    have := ht n (by exact_mod_cast hz)
    rw [Int.cast_natCast] at this
    rw [this, hd, (firstDigit_mod_pow hb0 hne1).2, hxn, (firstDigit_pow_mul hb1 hc1).2]
  have ht2 : t' n = (x' / b ^ a + e + c) % b := by
    have := ht' n (by exact_mod_cast hz')
    rw [Int.cast_natCast] at this
    rw [this, hd', (firstDigit_mod_pow hb0 hne1').2, hxn', (firstDigit_pow_mul hb1 hc2).2]
  exact add_mod_ne_of_mod_ne hD (ht1.symm.trans ((h n hnJ).trans ht2))

end Phase

end B0175
