module

public import B0101.Sieve
public import B0101.PrimeSums
public import B0101.ProductBounds

@[expose] public section

namespace B0101

open Finset Filter Real

def primesIoc (a b : ℕ) : Finset ℕ := {p ∈ Ioc a b | p.Prime}

noncomputable def sieveFactor (D : ℕ → Finset ℕ) (T : Finset ℕ) : ℝ :=
  ∏ p ∈ T, (1 - (#(D p) : ℝ) / p)

def SieveConditions (B : ℕ) (S : Finset ℕ) (D : ℕ → Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p ≤ B ∧ D p ⊆ range p ∧ #(D p) ≤ 4 ∧ (p = 2 → #(D p) ≤ 1) ∧
    (p = 3 → #(D p) ≤ 2)

theorem eventually_sieve_parameters {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᶠ B : ℕ in atTop, 16 ≤ B ∧
      64 * exp 144 * ((2 * d * (Nat.log 2 B + 1) : ℕ) : ℝ) ^ 128 ≤
        a * 2 ^ (24 * Nat.log 2 B + 27) ∧
      32 * ((10 * (Nat.log 2 B + 1) + 2 : ℕ) : ℝ) ≤ a * 2 ^ (10 * (Nat.log 2 B + 1)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have h1 := eventually_mul_pow_le_two_pow (64 * exp 144 * ((2 * d : ℕ) : ℝ) ^ 128 / a) 128
  have h2 := eventually_mul_pow_le_two_pow (384 / a) 1
  filter_upwards [eventually_ge_atTop 16, tendsto_nat_log_two_atTop.eventually h1,
    tendsto_nat_log_two_atTop.eventually h2] with B hB hk1 hk2
  refine ⟨hB, ?_, ?_⟩
  · set k := Nat.log 2 B
    have e : ((2 * d * (k + 1) : ℕ) : ℝ) ^ 128 =
        ((2 * d : ℕ) : ℝ) ^ 128 * ((k : ℝ) + 1) ^ 128 := by
      push_cast
      ring
    rw [e]
    have hk : (2 : ℝ) ^ k ≤ 2 ^ (24 * k + 27) := pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_left (hk1.trans hk) ha.le
    calc 64 * exp 144 * (((2 * d : ℕ) : ℝ) ^ 128 * ((k : ℝ) + 1) ^ 128)
        = a * (64 * exp 144 * ((2 * d : ℕ) : ℝ) ^ 128 / a * ((k : ℝ) + 1) ^ 128) := by
          field_simp
      _ ≤ a * 2 ^ (24 * k + 27) := this
  · set k := Nat.log 2 B
    have hk : (2 : ℝ) ^ k ≤ 2 ^ (10 * (k + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_left (hk2.trans hk) ha.le
    have e : a * (384 / a * ((k : ℝ) + 1) ^ 1) = 384 * ((k : ℝ) + 1) := by
      field_simp
    rw [e] at this
    push_cast
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem sieve_count_estimate {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 1 ≤ d) {B : ℕ}
    (hB : 16 ≤ B ∧
      64 * exp 144 * ((2 * d * (Nat.log 2 B + 1) : ℕ) : ℝ) ^ 128 ≤
        a * 2 ^ (24 * Nat.log 2 B + 27) ∧
      32 * ((10 * (Nat.log 2 B + 1) + 2 : ℕ) : ℝ) ≤ a * 2 ^ (10 * (Nat.log 2 B + 1)))
    (S : Finset ℕ) (D C : ℕ → Finset ℕ) (hS : SieveConditions B S D)
    (hC : ∀ p ∈ primesIoc (B ^ 2) (B ^ (2 * d)), C p ⊆ range p ∧ #(C p) ≤ 4)
    {n N ℓ : ℕ} (r : ℕ) (hN : B ^ (2 + 200 * d * (Nat.log 2 B + 1)) ≤ N) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ B ^ 2) :
    |(#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧
        ∀ p ∈ {p ∈ S | ¬ p ∣ ℓ} ∪ primesIoc (B ^ 2) (B ^ (2 * d)),
          x % p ∉ (if p ∈ {p ∈ S | ¬ p ∣ ℓ} then D p else C p)} : ℝ) -
      N / ℓ * (sieveFactor D {p ∈ S | ¬ p ∣ ℓ} * sieveFactor C (primesIoc (B ^ 2) (B ^ (2 * d))))|
      ≤ a / (64 * B ^ 2) * (N / ℓ) * sieveFactor D {p ∈ S | ¬ p ∣ ℓ} := by
  obtain ⟨hB16, hBexp, hBK⟩ := hB
  set k := Nat.log 2 B with hk
  set K := 10 * (k + 1) with hK
  set S' := {p ∈ S | ¬ p ∣ ℓ} with hS'
  set Bd := primesIoc (B ^ 2) (B ^ (2 * d)) with hBd
  set Ω : ℕ → Finset ℕ := fun p => if p ∈ S' then D p else C p with hΩdef
  have hB0 : B ≠ 0 := by omega
  have hBk : 2 ^ k ≤ B := Nat.pow_log_le_self 2 hB0
  have hBk1 : B < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  have hBR : (16 : ℝ) ≤ B := by exact_mod_cast hB16
  have hBpos : (0 : ℝ) < B := by linarith
  have hℓpos : 0 < ℓ := hℓ1
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hB0R : (B : ℝ) ≠ 0 := hBpos.ne'
  have hℓ0R : (ℓ : ℝ) ≠ 0 := hℓR.ne'
  have hB6pos : (0 : ℝ) < (B : ℝ) ^ 6 := pow_pos hBpos 6
  have hS'mem : ∀ p ∈ S', p ∈ S ∧ ¬ p ∣ ℓ := fun p hp => mem_filter.1 hp
  have hBdmem : ∀ p ∈ Bd, B ^ 2 < p ∧ p ≤ B ^ (2 * d) ∧ p.Prime := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact ⟨(mem_Ioc.1 h1).1, (mem_Ioc.1 h1).2, h2⟩
  have hBB : B < B ^ 2 := by nlinarith
  have hdisj : Disjoint S' Bd := by
    rw [disjoint_left]
    intro p hp hp'
    have := (hS p (hS'mem p hp).1).2.1
    have := (hBdmem p hp').1
    omega
  have hΩS : ∀ p ∈ S', Ω p = D p := fun p hp => by simp only [hΩdef, ite_eq_left hp]
  have hΩB : ∀ p ∈ Bd, Ω p = C p := fun p hp => by
    simp only [hΩdef, ite_eq_right (disjoint_left.1 hdisj.symm hp)]
  have hprime : ∀ p ∈ S' ∪ Bd, p.Prime := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · exact (hS p (hS'mem p h).1).1
    · exact (hBdmem p h).2.2
  have hcop : ∀ p ∈ S' ∪ Bd, Nat.Coprime p ℓ := by
    intro p hp
    rw [Nat.Prime.coprime_iff_not_dvd (hprime p hp)]
    rcases mem_union.1 hp with h | h
    · exact (hS'mem p h).2
    · intro hd
      have := Nat.le_of_dvd hℓpos hd
      have := (hBdmem p h).1
      omega
  have hΩsub : ∀ p ∈ S' ∪ Bd, Ω p ⊆ range p := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · rw [hΩS p h]
      exact (hS p (hS'mem p h).1).2.2.1
    · rw [hΩB p h]
      exact (hC p h).1
  have hΩ4 : ∀ p ∈ S' ∪ Bd, #(Ω p) ≤ 4 := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · rw [hΩS p h]
      exact (hS p (hS'mem p h).1).2.2.2.1
    · rw [hΩB p h]
      exact (hC p h).2
  have hmain := sieve_bound (S' ∪ Bd) Ω hℓpos r n N K (t := 8) (by norm_num) hprime hcop hΩsub
  have hprod : ∏ p ∈ S' ∪ Bd, (1 - (#(Ω p) : ℝ) / p) = sieveFactor D S' * sieveFactor C Bd := by
    rw [prod_union hdisj, sieveFactor, sieveFactor]
    congr 1
    · exact prod_congr rfl fun p hp => by rw [hΩS p hp]
    · exact prod_congr rfl fun p hp => by rw [hΩB p hp]
  rw [hprod] at hmain
  have hsubP : S' ∪ Bd ⊆ {p ∈ Ioc 0 (B ^ (2 * d)) | p.Prime} := by
    intro p hp
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨(hprime p hp).pos, ?_⟩, hprime p hp⟩
    rcases mem_union.1 hp with h | h
    · have := (hS p (hS'mem p h).1).2.1
      have : B ≤ B ^ (2 * d) := Nat.le_self_pow (by omega) B
      omega
    · exact (hBdmem p h).2.1
  set X : ℝ := ((2 * d * (k + 1) : ℕ) : ℝ) with hX
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hX]
    have : 1 ≤ 2 * d * (k + 1) := by nlinarith
    exact_mod_cast this
  have hG : ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p ≤ 18 + 16 * log X := by
    have h1 : ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p ≤ ∑ p ∈ S' ∪ Bd, 4 * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have : (#(Ω p) : ℝ) ≤ 4 := by exact_mod_cast hΩ4 p hp
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : ∑ p ∈ S' ∪ Bd, 4 * (p : ℝ)⁻¹ ≤
        4 * ∑ p ∈ Ioc 0 (B ^ (2 * d)) with p.Prime, (p : ℝ)⁻¹ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsubP (fun p _ _ => by positivity)) (by norm_num)
    have h3 := sum_inv_prime_le (B ^ (2 * d))
    have h4 : log (Nat.log 2 (B ^ (2 * d)) : ℝ) ≤ log X := by
      have hlt : Nat.log 2 (B ^ (2 * d)) < 2 * d * (k + 1) := by
        refine Nat.log_lt_of_lt_pow (pow_ne_zero _ hB0) ?_
        calc B ^ (2 * d) < (2 ^ (k + 1)) ^ (2 * d) := Nat.pow_lt_pow_left hBk1 (by omega)
          _ = 2 ^ (2 * d * (k + 1)) := by rw [← pow_mul]; ring_nf
      rcases Nat.eq_zero_or_pos (Nat.log 2 (B ^ (2 * d))) with h0 | h0
      · rw [h0, Nat.cast_zero, log_zero]
        exact log_nonneg hX1
      · refine log_le_log (by exact_mod_cast h0) ?_
        rw [hX]
        exact_mod_cast hlt.le
    linarith
  have hexp : exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) ≤ exp 144 * X ^ 128 := by
    have h1 : exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) ≤ exp (144 + ((128 : ℕ) : ℝ) * log X) :=
      exp_le_exp.2 (by push_cast; linarith)
    rw [exp_add, exp_nat_mul, exp_log (by linarith)] at h1
    exact h1
  have hcardP : #(S' ∪ Bd) ≤ B ^ (2 * d) := by
    calc #(S' ∪ Bd) ≤ #({p ∈ Ioc 0 (B ^ (2 * d)) | p.Prime}) := card_le_card hsubP
      _ ≤ #(Ioc 0 (B ^ (2 * d))) := card_filter_le _ _
      _ = B ^ (2 * d) := by rw [Nat.card_Ioc, Nat.sub_zero]
  have hR := sum_prod_card_le_le (S' ∪ Bd) (fun p => (#(Ω p) : ℝ)) (fun p _ => by positivity)
    (fun p hp => by exact_mod_cast hΩ4 p hp) K
  have hR2 : (K + 2 : ℝ) * (4 * #(S' ∪ Bd) + 1 : ℝ) ^ (K + 1) ≤
      (K + 2 : ℝ) * ((B : ℝ) ^ (2 * d + 3)) ^ (K + 1) := by
    have h1 : (4 * #(S' ∪ Bd) + 1 : ℝ) ≤ (B : ℝ) ^ (2 * d + 3) := by
      have h2 : (#(S' ∪ Bd) : ℝ) ≤ (B : ℝ) ^ (2 * d) := by exact_mod_cast hcardP
      have h3 : (1 : ℝ) ≤ (B : ℝ) ^ (2 * d) := one_le_pow₀ (by linarith)
      have h4 : (5 : ℝ) ≤ (B : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hBR 3
        norm_num at this
        linarith
      calc (4 * #(S' ∪ Bd) + 1 : ℝ) ≤ 5 * (B : ℝ) ^ (2 * d) := by linarith
        _ ≤ (B : ℝ) ^ 3 * (B : ℝ) ^ (2 * d) :=
            mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = (B : ℝ) ^ (2 * d + 3) := by ring
    gcongr
  have hlow : 4 / (B : ℝ) ^ 4 ≤ sieveFactor D S' := by
    refine prod_one_sub_div_ge (by omega) S' D fun p hp => ?_
    obtain ⟨h1, h2, _, h4, h5, h6⟩ := hS p (hS'mem p hp).1
    exact ⟨h1, h2, h4, h5, h6⟩
  have hNℓ : (0 : ℝ) ≤ N / ℓ := by positivity
  have hi : 2 * (N / ℓ : ℝ) * (exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) / 8 ^ (K + 1)) ≤
      a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) := by
    have h8 : (8 : ℝ) ^ (K + 1) = 2 ^ (30 * k + 33) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, hK]
      ring_nf
    have hB6 : (B : ℝ) ^ 6 ≤ 2 ^ (6 * k + 6) := by
      have : (B : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast hBk1.le
      calc (B : ℝ) ^ 6 ≤ (2 ^ (k + 1)) ^ 6 := pow_le_pow_left₀ (by positivity) this 6
        _ = 2 ^ (6 * k + 6) := by rw [← pow_mul]; ring_nf
    have hinner : 2 * exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) / 8 ^ (K + 1) ≤
        a / (32 * B ^ 6) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith), h8]
      have e : (2 : ℝ) ^ (30 * k + 33) = 2 ^ (24 * k + 27) * 2 ^ (6 * k + 6) := by
        rw [← pow_add]
        ring_nf
      rw [e]
      have hE := hexp
      have h0 : 0 ≤ exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) := (exp_pos _).le
      calc 2 * exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) * (32 * B ^ 6)
          = 64 * exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) * B ^ 6 := by ring
        _ ≤ 64 * (exp 144 * X ^ 128) * 2 ^ (6 * k + 6) := by
            gcongr
        _ = (64 * exp 144 * X ^ 128) * 2 ^ (6 * k + 6) := by ring
        _ ≤ (a * 2 ^ (24 * k + 27)) * 2 ^ (6 * k + 6) := by
            gcongr
        _ = a * (2 ^ (24 * k + 27) * 2 ^ (6 * k + 6)) := by ring
    calc 2 * (N / ℓ : ℝ) * (exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) / 8 ^ (K + 1))
        = (N / ℓ) * (2 * exp (8 * ∑ p ∈ S' ∪ Bd, (#(Ω p) : ℝ) / p) / 8 ^ (K + 1)) := by ring
      _ ≤ (N / ℓ) * (a / (32 * B ^ 6)) := mul_le_mul_of_nonneg_left hinner hNℓ
      _ = a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) := by
          field_simp; ring
  have hii : (K + 2 : ℝ) * ((B : ℝ) ^ (2 * d + 3)) ^ (K + 1) ≤
      a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) := by
    have hexpo : K + (2 * d + 3) * (K + 1) + 8 ≤ 2 + 200 * d * (k + 1) := by
      rw [hK]
      nlinarith [Nat.mul_le_mul_right k hd]
    have hKR : (32 : ℝ) * (K + 2) ≤ a * (B : ℝ) ^ K := by
      have h1 : (2 : ℝ) ^ K ≤ (B : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
      have h2 := hBK
      push_cast at h2
      have h3 := mul_le_mul_of_nonneg_left h1 ha.le
      linarith
    have hNR : (B : ℝ) ^ (2 + 200 * d * (k + 1)) ≤ N := by exact_mod_cast hN
    have hℓB : (ℓ : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hℓ
    have hpow : (B : ℝ) ^ K * (B : ℝ) ^ ((2 * d + 3) * (K + 1) + 8) ≤
        (B : ℝ) ^ (2 + 200 * d * (k + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by nlinarith [hexpo])
    rw [show a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) = a * N / (32 * ℓ * B ^ 6) by
      field_simp; ring]
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hℓR) hB6pos)]
    have e1 : ((B : ℝ) ^ (2 * d + 3)) ^ (K + 1) = (B : ℝ) ^ ((2 * d + 3) * (K + 1)) := by
      rw [← pow_mul]
    rw [e1]
    have hbig : (0 : ℝ) ≤ (B : ℝ) ^ ((2 * d + 3) * (K + 1)) := by positivity
    calc (K + 2 : ℝ) * (B : ℝ) ^ ((2 * d + 3) * (K + 1)) * (32 * ℓ * B ^ 6)
        ≤ (K + 2 : ℝ) * (B : ℝ) ^ ((2 * d + 3) * (K + 1)) * (32 * B ^ 2 * B ^ 6) := by
          gcongr
      _ = (32 * (K + 2 : ℝ)) * (B : ℝ) ^ ((2 * d + 3) * (K + 1) + 8) := by ring
      _ ≤ (a * (B : ℝ) ^ K) * (B : ℝ) ^ ((2 * d + 3) * (K + 1) + 8) := by gcongr
      _ = a * ((B : ℝ) ^ K * (B : ℝ) ^ ((2 * d + 3) * (K + 1) + 8)) := by ring
      _ ≤ a * (B : ℝ) ^ (2 + 200 * d * (k + 1)) := mul_le_mul_of_nonneg_left hpow ha.le
      _ ≤ a * N := mul_le_mul_of_nonneg_left hNR ha.le
  have hfinal : a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) +
      a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) ≤
        a / (64 * B ^ 2) * (N / ℓ) * sieveFactor D S' := by
    have e : a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) + a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4)
        = a / (64 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) := by
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hlow (mul_nonneg (div_nonneg ha.le (by positivity)) hNℓ)
  have hRfull : ∑ E ∈ (S' ∪ Bd).powerset with #E ≤ K + 1, ∏ p ∈ E, (#(Ω p) : ℝ) ≤
      a / (128 * B ^ 2) * (N / ℓ) * (4 / B ^ 4) := by
    refine hR.trans ?_
    exact hR2.trans hii
  show |(#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ S' ∪ Bd, x % p ∉ Ω p} : ℝ) -
      N / ℓ * (sieveFactor D S' * sieveFactor C Bd)| ≤ a / (64 * B ^ 2) * (N / ℓ) * sieveFactor D S'
  linarith

end B0101
