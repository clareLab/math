module

public import SelbergOrthogonality.Artin.Arith
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

lemma isUnit_iff_nf (a : O) : IsUnit a ↔ nf a = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg nf u.mul_inv
    rw [nf_mul, show (1 : O) = ((1 : ℤ) : O) by simp, nf_intCast] at h
    have h1 := nf_nonneg (u : O)
    have h2 := nf_nonneg ((u⁻¹ : Oˣ) : O)
    nlinarith [Int.eq_one_of_mul_eq_one_right h1 (by linarith)]
  · intro h
    refine isUnit_iff_exists_inv.mpr ⟨σ a, ?_⟩
    rw [mul_σ, h]; simp

lemma natAbs_nf (a : O) : ((nf a).natAbs : ℤ) = nf a := Int.natAbs_of_nonneg (nf_nonneg a)

lemma irreducible_of_nf_prime {a : O} {p : ℕ} (hp : p.Prime) (h : nf a = p) : Irreducible a := by
  refine ⟨fun hu => ?_, fun x y hxy => ?_⟩
  · rw [isUnit_iff_nf, h] at hu; exact hp.one_lt.ne' (by exact_mod_cast hu)
  · have hn := congrArg nf hxy
    rw [nf_mul, h] at hn
    have hx := nf_nonneg x
    have hy := nf_nonneg y
    have hd : (nf x).natAbs * (nf y).natAbs = p := by
      rw [← Int.natAbs_mul, ← hn, Int.natAbs_natCast]
    rcases (Nat.prime_mul_iff.mp (hd ▸ hp)) with ⟨_, h1⟩ | ⟨_, h1⟩
    · right; rw [isUnit_iff_nf, ← natAbs_nf, h1]; rfl
    · left; rw [isUnit_iff_nf, ← natAbs_nf, h1]; rfl

lemma ZMod_three_dvd {p : ℕ} [hp : Fact p.Prime] {w : ZMod p} (h3 : w ^ 3 = 1) (h1 : w ≠ 1) :
    p % 3 = 1 := by
  have hw : w ≠ 0 := by rintro rfl; simp at h3
  set u := Units.mk0 w hw
  have hu3 : u ^ 3 = 1 := Units.ext (by simp [u, h3])
  have hu1 : u ≠ 1 := fun h => h1 (by simpa [u] using congrArg Units.val h)
  have ho : orderOf u = 3 :=
    orderOf_eq_prime hu3 hu1
  have hd := orderOf_dvd_card (x := u)
  rw [ho, ZMod.card_units] at hd
  have := hp.out.two_le
  omega

lemma inert_dvd {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) {a : O} (h : (p : ℤ) ∣ nf a) :
    (p : O) ∣ a := by
  have := Fact.mk hp
  have hz : ((cx a : ZMod p)) ^ 2 - (cx a : ZMod p) * (cy a : ZMod p) + (cy a : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    simpa [nf] using this
  have hy : (cy a : ZMod p) = 0 := by
    by_contra hy
    set z := (cx a : ZMod p) / (cy a : ZMod p)
    have hz2 : z ^ 2 - z + 1 = 0 := by
      have key : (z ^ 2 - z + 1) * (cy a : ZMod p) ^ 2 = (cx a : ZMod p) ^ 2 -
          (cx a : ZMod p) * (cy a : ZMod p) + (cy a : ZMod p) ^ 2 := by
        simp only [z]; field_simp
      rw [hz] at key
      exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 2 hy)
    have h3 : (-z) ^ 3 = 1 := by linear_combination (-(z + 1)) * hz2
    have h1 : -z ≠ 1 := by
      intro hz1
      have : z = -1 := by linear_combination -hz1
      rw [this] at hz2
      have h30 : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hz2
      rw [ZMod.natCast_eq_zero_iff] at h30
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h30
      omega
    have := ZMod_three_dvd h3 h1
    omega
  have hx : (cx a : ZMod p) = 0 := by
    rw [hy] at hz; simpa using hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x + y * η, ?_⟩
  conv_lhs => rw [coord_spec a, hx, hy]
  push_cast; ring

lemma inert_prime {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) : Prime (p : O) := by
  refine ⟨by exact_mod_cast hp.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · rw [isUnit_iff_nf, show (p : O) = ((p : ℤ) : O) by simp, nf_intCast] at hu
    have : (p : ℤ) ^ 2 = 1 := hu
    have := hp.two_le
    nlinarith
  · obtain ⟨c, hc⟩ := hab
    have hpn : (p : ℤ) ∣ nf a * nf b := by
      rw [← nf_mul, hc, nf_mul, show (p : O) = ((p : ℤ) : O) by simp, nf_intCast]
      exact ⟨p * nf c, by ring⟩
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hpn with h' | h'
    · exact Or.inl (inert_dvd hp h2 h')
    · exact Or.inr (inert_dvd hp h2 h')

lemma split_exists {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) : ∃ π : O, nf π = p := by
  have := Fact.mk hp
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hd
  set w : ZMod p := (g : ZMod p)
  have hw3 : w ^ 3 = 1 := by
    have := pow_orderOf_eq_one g; rw [hg] at this; simpa [w] using congrArg Units.val this
  have hw1 : w ≠ 1 := by
    intro h
    have : g = 1 := Units.ext (by simpa [w] using h)
    rw [this, orderOf_one] at hg; omega
  have hq : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw1)
  set n : ℤ := (w.val : ℤ)
  have hnw : ((n : ℤ) : ZMod p) = w := by simp only [n, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hn : (p : ℤ) ∣ n ^ 2 + n + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hnw]; exact hq
  have hnf : nf ((n : O) - η) = n ^ 2 + n + 1 := by
    simp only [nf]
    rw [(coord_of n (-1) (by push_cast; ring)).1, (coord_of n (-1) (by push_cast; ring)).2]
    ring
  have hnp : ¬ Prime (p : O) := by
    intro hpr
    have hdvd : (p : O) ∣ ((n : O) - η) * σ ((n : O) - η) := by
      rw [mul_σ, hnf]
      obtain ⟨k, hk⟩ := hn
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    have hcy : ∀ b : O, (p : O) ∣ b → (p : ℤ) ∣ cy b := by
      rintro b ⟨c, rfl⟩
      rw [show (p : O) = ((p : ℤ) : O) by simp, cy_intCast_mul]
      exact dvd_mul_right _ _
    rcases hpr.dvd_or_dvd hdvd with h | h
    · have := hcy _ h
      rw [show (n : O) - η = ((n : ℤ) : O) + ((-1 : ℤ) : O) * η by push_cast; ring,
        (coord_of n (-1) rfl).2] at this
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) (by simpa using this)
      have := hp.two_le; omega
    · have := hcy _ h
      rw [cy_σ, show (n : O) - η = ((n : ℤ) : O) + ((-1 : ℤ) : O) * η by push_cast; ring,
        (coord_of n (-1) rfl).2] at this
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) (by simpa using this)
      have := hp.two_le; omega
  have hnirr : ¬ Irreducible (p : O) := fun h => hnp (UniqueFactorizationMonoid.irreducible_iff_prime.mp h)
  have hpu : ¬ IsUnit (p : O) := by
    rw [isUnit_iff_nf, show (p : O) = ((p : ℤ) : O) by simp, nf_intCast]
    have := hp.two_le; intro h; nlinarith
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : O, (p : O) = x * y ∧ ¬ IsUnit x ∧ ¬ IsUnit y := by
    by_contra hc
    push Not at hc
    exact hnirr ⟨hpu, fun x y h => by
      by_cases hx : IsUnit x
      · exact Or.inl hx
      · exact Or.inr (hc x y h hx)⟩
  refine ⟨x, ?_⟩
  have hn2 := congrArg nf hxy
  rw [nf_mul, show (p : O) = ((p : ℤ) : O) by simp, nf_intCast] at hn2
  rw [isUnit_iff_nf] at hx hy
  have hd2 : (nf x).natAbs ∣ p ^ 2 := by
    refine ⟨(nf y).natAbs, ?_⟩
    rw [← Int.natAbs_mul, ← hn2, Int.natAbs_pow, Int.natAbs_natCast]
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).mp hd2
  have hx' : nf x = (p : ℤ) ^ k := by rw [← natAbs_nf, hk']; push_cast; ring
  interval_cases k
  · simp at hx'; exact absurd hx' hx
  · simpa using hx'
  · rw [hx'] at hn2
    have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
    have : nf y = 1 := by
      have := mul_left_cancel₀ hp0 (hn2.symm.trans (mul_one _).symm)
      exact this
    exact absurd this hy

end Selberg.Artin
