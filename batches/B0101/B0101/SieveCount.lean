module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0101

open Finset

theorem abs_card_filter_Ico_modEq_sub_le {M : ℕ} (hM : 0 < M) (n N c : ℕ) :
    |(#{x ∈ Ico n (n + N) | x ≡ c [MOD M]} : ℝ) - N / M| ≤ 1 := by
  have h := Nat.Ico_filter_modEq_card n (n + N) hM c
  set A : ℚ := (((n + N : ℕ) : ℚ) - c) / M with hA
  set A' : ℚ := ((n : ℚ) - c) / M with hA'
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hdiff : A = A' + N / M := by
    rw [hA, hA']
    push_cast
    field_simp
    ring
  have h1 := Int.le_ceil A
  have h2 := Int.ceil_lt_add_one A
  have h3 := Int.le_ceil A'
  have h4 := Int.ceil_lt_add_one A'
  have hN0 : (0 : ℚ) ≤ N / M := by positivity
  have hnn : 0 ≤ ⌈A⌉ - ⌈A'⌉ := by
    have : (-1 : ℚ) < ((⌈A⌉ - ⌈A'⌉ : ℤ) : ℚ) := by push_cast; linarith
    have : (-1 : ℤ) < ⌈A⌉ - ⌈A'⌉ := by exact_mod_cast this
    omega
  rw [max_eq_left hnn] at h
  have hq : |((#{x ∈ Ico n (n + N) | x ≡ c [MOD M]} : ℕ) : ℚ) - N / M| ≤ 1 := by
    have e : ((#{x ∈ Ico n (n + N) | x ≡ c [MOD M]} : ℕ) : ℚ) = ((⌈A⌉ - ⌈A'⌉ : ℤ) : ℚ) := by
      rw [← h]
      push_cast
      rfl
    rw [e, abs_le]
    push_cast
    constructor <;> linarith
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  exact this

theorem card_filter_range_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (hP : ∀ c, P c ↔ P (c % a))
    (hQ : ∀ c, Q c ↔ Q (c % b)) :
    #{c ∈ range (a * b) | P c ∧ Q c} = #{c ∈ range a | P c} * #{c ∈ range b | Q c} := by
  rw [← card_product]
  refine card_nbij' (fun c => (c % a, c % b)) (fun u => (Nat.chineseRemainder hab u.1 u.2 : ℕ))
    ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hc ⊢
    exact ⟨⟨Nat.mod_lt c ha, (hP c).1 hc.2.1⟩, ⟨Nat.mod_lt c hb, (hQ c).1 hc.2.2⟩⟩
  · intro u hu
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hu ⊢
    have hcr := (Nat.chineseRemainder hab u.1 u.2).2
    refine ⟨Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne', ?_, ?_⟩
    · rw [hP, hcr.1, Nat.mod_eq_of_lt hu.1.1]
      exact hu.1.2
    · rw [hQ, hcr.2, Nat.mod_eq_of_lt hu.2.1]
      exact hu.2.2
  · intro c hc
    simp only [mem_coe, mem_filter, mem_range] at hc
    have hcr := (Nat.chineseRemainder hab (c % a) (c % b)).2
    have h1 : (Nat.chineseRemainder hab (c % a) (c % b) : ℕ) ≡ c [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hab).1
        ⟨hcr.1.trans (Nat.mod_modEq c a), hcr.2.trans (Nat.mod_modEq c b)⟩
    have h2 := Nat.chineseRemainder_lt_mul hab (c % a) (c % b) ha.ne' hb.ne'
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hc.1] at h1
  · intro u hu
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hu
    have hcr := (Nat.chineseRemainder hab u.1 u.2).2
    simp only
    rw [hcr.1, hcr.2, Nat.mod_eq_of_lt hu.1.1, Nat.mod_eq_of_lt hu.2.1]

theorem card_residues_sieve (Ω : ℕ → Finset ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℕ) (D : Finset ℕ)
    (hprime : ∀ p ∈ D, p.Prime) (hcop : ∀ p ∈ D, Nat.Coprime p ℓ)
    (hΩ : ∀ p ∈ D, Ω p ⊆ range p) :
    #{c ∈ range (ℓ * ∏ p ∈ D, p) | c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p} =
      ∏ p ∈ D, #(Ω p) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, mul_one, card_eq_one]
    refine ⟨r % ℓ, ?_⟩
    ext c
    simp only [mem_filter, mem_range, mem_singleton, notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt h1] at h2
    · rintro rfl
      exact ⟨Nat.mod_lt r hℓ, Nat.mod_modEq r ℓ⟩
  | @insert p D hp ih =>
    have hpP := hprime p (mem_insert_self p D)
    have ih' := ih (fun q hq => hprime q (mem_insert_of_mem hq))
      (fun q hq => hcop q (mem_insert_of_mem hq)) (fun q hq => hΩ q (mem_insert_of_mem hq))
    set b := ℓ * ∏ q ∈ D, q with hb
    have hb0 : 0 < b := by
      rw [hb]
      exact Nat.mul_pos hℓ (prod_pos fun q hq => (hprime q (mem_insert_of_mem hq)).pos)
    have hcopb : Nat.Coprime p b := by
      rw [hb]
      refine Nat.Coprime.mul_right (hcop p (mem_insert_self p D)) ?_
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine (Nat.coprime_primes hpP (hprime q (mem_insert_of_mem hq))).2 ?_
      rintro rfl
      exact hp hq
    have hdvd : ∀ q ∈ D, q ∣ b := fun q hq =>
      Dvd.dvd.mul_left (dvd_prod_of_mem _ hq) ℓ
    have hℓb : ℓ ∣ b := Dvd.intro _ rfl
    have e1 : ℓ * ∏ q ∈ insert p D, q = p * b := by
      rw [prod_insert hp, hb]
      ring
    have e2 : {c ∈ range (ℓ * ∏ q ∈ insert p D, q) |
        c ≡ r [MOD ℓ] ∧ ∀ q ∈ insert p D, c % q ∈ Ω q} =
        {c ∈ range (p * b) | c % p ∈ Ω p ∧ (c ≡ r [MOD ℓ] ∧ ∀ q ∈ D, c % q ∈ Ω q)} := by
      rw [e1]
      refine filter_congr fun c _ => ?_
      simp only [mem_insert, forall_eq_or_imp]
      tauto
    rw [e2, card_filter_range_mul hpP.pos hb0 hcopb]
    · have e3 : #{c ∈ range p | c % p ∈ Ω p} = #(Ω p) := by
        congr 1
        ext c
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          rwa [Nat.mod_eq_of_lt h1] at h2
        · intro h
          have := mem_range.1 (hΩ p (mem_insert_self p D) h)
          exact ⟨this, by rwa [Nat.mod_eq_of_lt this]⟩
      rw [e3, ih', prod_insert hp]
    · intro c
      rw [Nat.mod_mod]
    · intro c
      have h1 : c % b % ℓ = c % ℓ := Nat.mod_mod_of_dvd c hℓb
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨?_, fun q hq => ?_⟩
        · unfold Nat.ModEq at h2 ⊢
          rw [h1]
          exact h2
        · rw [Nat.mod_mod_of_dvd c (hdvd q hq)]
          exact h3 q hq
      · rintro ⟨h2, h3⟩
        refine ⟨?_, fun q hq => ?_⟩
        · unfold Nat.ModEq at h2 ⊢
          rw [← h1]
          exact h2
        · rw [← Nat.mod_mod_of_dvd c (hdvd q hq)]
          exact h3 q hq

theorem abs_card_sieve_condition_sub_le (Ω : ℕ → Finset ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r n N : ℕ)
    (D : Finset ℕ) (hprime : ∀ p ∈ D, p.Prime) (hcop : ∀ p ∈ D, Nat.Coprime p ℓ)
    (hΩ : ∀ p ∈ D, Ω p ⊆ range p) :
    |(#{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ D, x % p ∈ Ω p} : ℝ) -
        N / ℓ * ∏ p ∈ D, ((#(Ω p) : ℝ) / p)| ≤ ∏ p ∈ D, (#(Ω p) : ℝ) := by
  set M := ℓ * ∏ p ∈ D, p with hMdef
  have hM : 0 < M := Nat.mul_pos hℓ (prod_pos fun q hq => (hprime q hq).pos)
  have hdvd : ∀ q ∈ D, q ∣ M := fun q hq => Dvd.dvd.mul_left (dvd_prod_of_mem _ hq) ℓ
  have hℓM : ℓ ∣ M := Dvd.intro _ rfl
  have hper : ∀ x, (x ≡ r [MOD ℓ] ∧ ∀ p ∈ D, x % p ∈ Ω p) ↔
      (x % M ≡ r [MOD ℓ] ∧ ∀ p ∈ D, x % M % p ∈ Ω p) := by
    intro x
    have h1 : x % M % ℓ = x % ℓ := Nat.mod_mod_of_dvd x hℓM
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨?_, fun q hq => ?_⟩
      · unfold Nat.ModEq at h2 ⊢
        rw [h1]
        exact h2
      · rw [Nat.mod_mod_of_dvd x (hdvd q hq)]
        exact h3 q hq
    · rintro ⟨h2, h3⟩
      refine ⟨?_, fun q hq => ?_⟩
      · unfold Nat.ModEq at h2 ⊢
        rw [← h1]
        exact h2
      · rw [← Nat.mod_mod_of_dvd x (hdvd q hq)]
        exact h3 q hq
  have hRcard : (#{c ∈ range M | c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p} : ℝ) =
      ∏ p ∈ D, (#(Ω p) : ℝ) := by
    rw [hMdef]
    exact_mod_cast card_residues_sieve Ω hℓ r D hprime hcop hΩ
  have hsplit : #{x ∈ Ico n (n + N) | x ≡ r [MOD ℓ] ∧ ∀ p ∈ D, x % p ∈ Ω p} =
      ∑ c ∈ range M with c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p,
        #{x ∈ Ico n (n + N) | x ≡ c [MOD M]} := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x % M) (t := range M)
      (fun x _ => mem_range.2 (Nat.mod_lt x hM))]
    rw [← sum_filter_add_sum_filter_not (range M)
      (fun c => c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p)]
    rw [sum_eq_zero (s := filter (fun c => ¬ (c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p)) (range M)),
      add_zero]
    · refine sum_congr rfl fun c hc => ?_
      obtain ⟨hcM, hpc⟩ := mem_filter.1 hc
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        refine ⟨h1, ?_⟩
        show x % M = c % M
        rw [h2, Nat.mod_eq_of_lt (mem_range.1 hcM)]
      · rintro ⟨h1, h2⟩
        have h3 : x % M = c := by
          have : x % M = c % M := h2
          rwa [Nat.mod_eq_of_lt (mem_range.1 hcM)] at this
        refine ⟨⟨h1, (hper x).2 ?_⟩, h3⟩
        rw [h3]
        exact hpc
    · intro c hc
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxc
      obtain ⟨_, hpx⟩ := mem_filter.1 hx
      have := (hper x).1 hpx
      rw [hxc] at this
      exact (mem_filter.1 hc).2 this
  have hmain : N / ℓ * ∏ p ∈ D, ((#(Ω p) : ℝ) / p) =
      (#{c ∈ range M | c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p} : ℝ) * (N / M) := by
    rw [hRcard, hMdef, prod_div_distrib]
    push_cast
    have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have hP : (∏ p ∈ D, (p : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun q hq => by exact_mod_cast (hprime q hq).ne_zero
    field_simp
  rw [hsplit, hmain, ← hRcard]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  calc |∑ c ∈ range M with c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p,
        ((#{x ∈ Ico n (n + N) | x ≡ c [MOD M]} : ℝ) - N / M)|
      ≤ ∑ c ∈ range M with c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p,
          |(#{x ∈ Ico n (n + N) | x ≡ c [MOD M]} : ℝ) - N / M| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ range M with c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p, (1 : ℝ) :=
        sum_le_sum fun c _ => abs_card_filter_Ico_modEq_sub_le hM n N c
    _ = #{c ∈ range M | c ≡ r [MOD ℓ] ∧ ∀ p ∈ D, c % p ∈ Ω p} := by
        rw [sum_const, nsmul_eq_mul, mul_one]

end B0101
