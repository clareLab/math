module

public import B0040.Main.LinM
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace B0064

open B0040

theorem geom_sum_of_pow_eq_one {n : ℕ} {x : ℂ} (hx : x ^ n = 1) :
    ∑ i ∈ Finset.range n, x ^ i = if x = 1 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hx, sub_self, zero_div]

section Idempotent

variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def spectralIdempotent (n : ℕ) (ξ : ℂ) (u : A) (k : ℕ) : A :=
  (n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, (ξ⁻¹) ^ (k * i) • u ^ i

variable {n : ℕ} {ξ : ℂ} {u : A}

theorem mul_spectralIdempotent (hn : 0 < n) (hξ : IsPrimitiveRoot ξ n) (hu : u ^ n = 1)
    (k : ℕ) : u * spectralIdempotent n ξ u k = ξ ^ k • spectralIdempotent n ξ u k := by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hn.ne'
  set f : ℕ → A := fun i => (ξ⁻¹) ^ (k * i) • u ^ i with hf
  have hshift : ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.range n, f i := by
    have e1 := Finset.sum_range_succ f n
    have e2 := Finset.sum_range_succ' f n
    have hfn : f n = f 0 := by
      show (ξ⁻¹) ^ (k * n) • u ^ n = (ξ⁻¹) ^ (k * 0) • u ^ 0
      rw [hu, mul_zero, pow_zero, pow_zero, pow_mul', inv_pow, hξ.pow_eq_one, inv_one, one_pow]
    rw [hfn] at e1
    exact add_right_cancel (e2.symm.trans e1)
  have hterm : ∀ i, u * f i = ξ ^ k • f (i + 1) := by
    intro i
    simp only [hf, smul_smul, mul_smul_comm, ← pow_succ']
    congr 1
    rw [mul_add, mul_one, pow_add, ← mul_assoc, mul_comm (ξ ^ k), mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hξ0, one_pow, mul_one]
  have hsum : u * ∑ i ∈ Finset.range n, f i = ξ ^ k • ∑ i ∈ Finset.range n, f i := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum, hshift]
  show u * ((n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, f i) =
    ξ ^ k • ((n : ℂ)⁻¹ • ∑ i ∈ Finset.range n, f i)
  rw [mul_smul_comm, hsum, smul_comm]

theorem pow_mul_spectralIdempotent (hn : 0 < n) (hξ : IsPrimitiveRoot ξ n) (hu : u ^ n = 1)
    (k i : ℕ) : u ^ i * spectralIdempotent n ξ u k = ξ ^ (k * i) • spectralIdempotent n ξ u k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, mul_spectralIdempotent hn hξ hu, smul_smul,
      mul_add, mul_one, pow_add, mul_comm]

theorem spectralIdempotent_mul (hn : 0 < n) (hξ : IsPrimitiveRoot ξ n) (hu : u ^ n = 1)
    {k l : ℕ} (hk : k < n) (hl : l < n) :
    spectralIdempotent n ξ u k * spectralIdempotent n ξ u l =
      if k = l then spectralIdempotent n ξ u k else 0 := by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hn.ne'
  set x : ℂ := (ξ⁻¹) ^ k * ξ ^ l with hx
  have hxn : x ^ n = 1 := by
    rw [hx, mul_pow, ← pow_mul, ← pow_mul, mul_comm k n, mul_comm l n, pow_mul, pow_mul,
      inv_pow, hξ.pow_eq_one, inv_one, one_pow, one_pow, one_mul]
  have hx1 : x = 1 ↔ k = l := by
    rw [hx, inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ hξ0)]
    exact ⟨fun h => hξ.pow_inj hk hl h, fun h => by rw [h]⟩
  have e : spectralIdempotent n ξ u k * spectralIdempotent n ξ u l =
      ((n : ℂ)⁻¹ * ∑ i ∈ Finset.range n, x ^ i) • spectralIdempotent n ξ u l := by
    rw [spectralIdempotent, smul_mul_assoc, Finset.sum_mul]
    simp only [smul_mul_assoc, pow_mul_spectralIdempotent hn hξ hu, smul_smul]
    rw [← Finset.sum_smul, smul_smul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx, mul_pow, ← pow_mul, ← pow_mul, mul_comm l i]
  rw [e, geom_sum_of_pow_eq_one hxn]
  by_cases hkl : k = l
  · subst hkl
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [ite_eq_left (hx1.mpr rfl), ite_eq_left rfl, inv_mul_cancel₀ hn', one_smul]
  · rw [ite_eq_right (fun h => hkl (hx1.mp h)), ite_eq_right hkl, mul_zero, zero_smul]

theorem sum_spectralIdempotent (hn : 0 < n) (hξ : IsPrimitiveRoot ξ n) :
    ∑ k ∈ Finset.range n, spectralIdempotent n ξ u k = 1 := by
  have hinv := hξ.inv
  have hinner : ∀ i ∈ Finset.range n,
      (∑ k ∈ Finset.range n, (ξ⁻¹) ^ (k * i)) • u ^ i = if i = 0 then (n : ℂ) • 1 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e : ∑ k ∈ Finset.range n, (ξ⁻¹) ^ (k * i) = ∑ k ∈ Finset.range n, ((ξ⁻¹) ^ i) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
    have hpow : ((ξ⁻¹) ^ i) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hinv.pow_eq_one, one_pow]
    rw [e, geom_sum_of_pow_eq_one hpow]
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · have hne : (ξ⁻¹) ^ i ≠ 1 := fun h =>
        hi0 (Nat.eq_zero_of_dvd_of_lt (hinv.pow_eq_one_iff_dvd i |>.mp h) hi)
      rw [ite_eq_right hne, ite_eq_right hi0, zero_smul]
  simp only [spectralIdempotent]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range n) 0,
    ite_eq_left (Finset.mem_range.mpr hn), smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), one_smul]

theorem commute_spectralIdempotent {a : A} (ha : Commute a u) (k : ℕ) :
    Commute a (spectralIdempotent n ξ u k) :=
  (Commute.sum_right _ _ _ fun i _ => (ha.pow_right i).smul_right _).smul_right _

end Idempotent

section Sum

variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def spectralSum (n : ℕ) (ξ : ℂ) (u : A) (c : ℕ → ℂ) : A :=
  ∑ k ∈ Finset.range n, c k • spectralIdempotent n ξ u k

variable {n : ℕ} {ξ : ℂ} {u : A}

theorem spectralSum_mul (hn : 0 < n) (hξ : IsPrimitiveRoot ξ n) (hu : u ^ n = 1)
    (c c' : ℕ → ℂ) :
    spectralSum n ξ u c * spectralSum n ξ u c' = spectralSum n ξ u (c * c') := by
  rw [spectralSum, spectralSum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have e : ∀ l ∈ Finset.range n, c k • spectralIdempotent n ξ u k * c' l •
      spectralIdempotent n ξ u l =
      if k = l then (c k * c' k) • spectralIdempotent n ξ u k else 0 := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [smul_mul_smul_comm, spectralIdempotent_mul hn hξ hu hk hl]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hkl, ite_eq_right hkl, smul_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq (Finset.range n) k,
    ite_eq_left (Finset.mem_range.mpr hk),
    Pi.mul_apply]

theorem spectralSum_pow (hn : 0 < n) (hξ : IsPrimitiveRoot ξ n) (hu : u ^ n = 1)
    (c : ℕ → ℂ) (N : ℕ) : spectralSum n ξ u c ^ N = spectralSum n ξ u (c ^ N) := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero, eq_comm]
    simp only [spectralSum, Pi.one_apply, one_smul]
    exact sum_spectralIdempotent hn hξ
  | succ N ih => rw [pow_succ, ih, spectralSum_mul hn hξ hu, pow_succ]

theorem spectralSum_pow_eq (hn : 0 < n) (hξ : IsPrimitiveRoot ξ n) (hu : u ^ n = 1) (N : ℕ) :
    spectralSum n ξ u (fun k => ξ ^ (k * N)) = u ^ N := by
  have h1 : spectralSum n ξ u (fun k => ξ ^ k) = u := by
    conv_rhs => rw [← mul_one u, ← sum_spectralIdempotent (u := u) hn hξ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_spectralIdempotent hn hξ hu k).symm
  rw [← h1, spectralSum_pow hn hξ hu, h1]
  congr 1
  funext k
  rw [Pi.pow_apply, pow_mul]

theorem commute_spectralSum {a : A} (ha : Commute a u) (c : ℕ → ℂ) :
    Commute a (spectralSum n ξ u c) :=
  Commute.sum_right _ _ _ fun k _ => (commute_spectralIdempotent ha k).smul_right _

end Sum

section Root

variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def spectralRoot (m r : ℕ) (u : A) : A :=
  spectralSum r (ω r) u fun k => ω m ^ k

variable {m p r : ℕ} {u : A}

theorem ω_pow_of_eq_mul (hm : m = p * r) (hp : 0 < p) (hr : 0 < r) : ω m ^ p = ω r := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have hd : m / r = p := by rw [hm, Nat.mul_div_cancel _ hr]
  have h := ω_pow_div hm0 hr (show r ∣ m from hm ▸ dvd_mul_left r p)
  rwa [hd] at h

theorem spectralRoot_pow (hm : m = p * r) (hp : 0 < p) (hr : 0 < r) (hu : u ^ r = 1) :
    spectralRoot m r u ^ p = u := by
  rw [spectralRoot, spectralSum_pow hr (ω_prim hr) hu]
  conv_rhs => rw [← pow_one u, ← spectralSum_pow_eq hr (ω_prim hr) hu 1]
  congr 1
  funext k
  rw [Pi.pow_apply, mul_one, ← pow_mul, mul_comm, pow_mul, ω_pow_of_eq_mul hm hp hr]

theorem spectralRoot_pow_self (hm : m = p * r) (hp : 0 < p) (hr : 0 < r) (hu : u ^ r = 1) :
    spectralRoot m r u ^ m = 1 := by
  rw [show spectralRoot m r u ^ m = (spectralRoot m r u ^ p) ^ r by rw [← pow_mul, ← hm],
    spectralRoot_pow hm hp hr hu, hu]

theorem commute_spectralRoot {a : A} (ha : Commute a u) : Commute a (spectralRoot m r u) :=
  commute_spectralSum ha _

theorem commute_spectralRoot_spectralRoot {u' : A} (h : Commute u u') :
    Commute (spectralRoot m r u) (spectralRoot m r u') :=
  commute_spectralRoot (commute_spectralRoot h.symm).symm

end Root

end B0064
