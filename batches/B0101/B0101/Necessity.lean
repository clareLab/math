module

public import B0101.Certificates
public import Mathlib.Algebra.BigOperators.Associated

@[expose] public section

namespace B0101

open Finset

theorem residueTest_of_periodic {B q : ℕ} (hq : q ∈ Icc 1 B) {h : ℕ → ℝ}
    (hh : Function.Periodic h q) : ResidueTest B 1 h := by
  have hq0 : 0 < q := (mem_Icc.1 hq).1
  have h1 : ResidueTest B 1 (fun x => (fun r (_ : ℕ) => h r) (x % q) x) :=
    ResidueTest.branch hq0 (fun r _ => h r) (fun r _ => by
      rw [Nat.lcm_one_left]
      exact ResidueTest.const hq (h r))
  have e : (fun x => (fun r (_ : ℕ) => h r) (x % q) x) = h := funext fun x => periodic_mod hh x
  rwa [e] at h1

theorem residueTest_sum {B : ℕ} (hB : 1 ≤ B) {ι : Type*} (S : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ S, ResidueTest B 1 (g i)) : ResidueTest B 1 (fun x => ∑ i ∈ S, g i x) := by
  have h := Finset.sum_induction g (fun φ => ResidueTest B 1 φ)
    (fun φ ψ hφ hψ => ResidueTest.add hφ hψ) (ResidueTest.const (mem_Icc.2 ⟨le_rfl, hB⟩) 0) hg
  have e : (∑ i ∈ S, g i) = fun x => ∑ i ∈ S, g i x := funext fun x => Finset.sum_apply x S g
  rwa [e] at h

theorem necessary_moduli :
    ∀ (B N n : ℕ) (T : Finset ℕ) (Θ : ℕ → Prop) (f : ℕ → ℝ), 1 ≤ B → 4 * B ^ 3 ≤ N →
      T ⊆ Icc 1 B → IsCertificate B n N Θ f → DependsOnlyOnResidues T f →
      ∀ p r : ℕ, p.Prime → 4 * B ^ 2 * p ≤ N →
        (∀ x ∈ Ico n (n + N), x ≡ r [MOD p] → ¬ Θ x) → ∃ q ∈ T, p ∣ q := by
  intro B N n T Θ f hB hN hT ⟨hf, hneg, hpos⟩ hdep p r hp hfit hfail
  by_contra hnot
  push Not at hnot
  set Q := ∏ q ∈ Icc 1 B with ¬ p ∣ q, q with hQdef
  set P' := p + Q with hP'
  have hQ : ∀ q ∈ Icc 1 B, ¬ p ∣ q → q ∣ Q := fun q hq hpq =>
    dvd_prod_of_mem _ (mem_filter.2 ⟨hq, hpq⟩)
  have hpQ : ¬ p ∣ Q := by
    intro h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    exact (mem_filter.1 hq).2 hpq
  have hcop : ∀ q ∈ Icc 1 B, Nat.Coprime P' q := by
    intro q hq
    obtain ⟨hq1, hqB⟩ := mem_Icc.1 hq
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓP hℓq
    have hℓB : ℓ ≤ B := (Nat.le_of_dvd (by omega) hℓq).trans hqB
    by_cases hℓp : ℓ = p
    · rw [hℓp] at hℓP
      exact hpQ ((Nat.dvd_add_right (dvd_refl p)).1 hℓP)
    · have hpℓ : ¬ p ∣ ℓ := fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 h).symm
      have hℓQ : ℓ ∣ Q := hQ ℓ (mem_Icc.2 ⟨hℓ.one_lt.le, hℓB⟩) hpℓ
      have hℓp' : ℓ ∣ p := (Nat.dvd_add_left hℓQ).1 hℓP
      exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).1 hℓp')
  have hP'0 : 0 < P' := by
    have := hp.pos
    omega
  obtain ⟨a, ha1, ha2, ha⟩ := exists_mem_Ico_modEq hp.pos n r
  obtain ⟨c, hc, -, hsum⟩ := progression_weights n a hB hP'0 hcop hN
  have hshift : ∀ k, f (a + P' * k) = f (a + p * k) := by
    intro k
    apply hdep
    intro q hq
    have hqQ : q ∣ Q := hQ q (hT hq) (hnot q hq)
    have e : a + P' * k = a + p * k + Q * k := by rw [hP']; ring
    rw [e]
    have h0 : Q * k ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hqQ k)
    simpa using Nat.ModEq.add_left (a + p * k) h0
  have hle : ∑ k ∈ range (4 * B ^ 2 - 1), c k * f (a + P' * k) ≤ 0 := by
    refine sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (hc k (mem_range.1 hk)).1 ?_
    rw [hshift k]
    have hmem := progression_mem_Ico ha1 ha2 hfit (mem_range.1 hk)
    exact hneg _ hmem (hfail _ hmem (progression_modEq ha k))
  rw [hsum f hf] at hle
  linarith

theorem sieving_moduli_characterisation :
    ∀ (B N n : ℕ) (S T : Finset ℕ) (F : ℕ → ℕ), 1 ≤ B → 4 * B ^ 3 ≤ N → T ⊆ Icc 1 B →
      (∀ p ∈ S, p.Prime ∧ p ≤ B) →
      (∀ p ∈ S, ∀ x y, x ≡ y [MOD p] → (p ∣ F x ↔ p ∣ F y)) →
      (∀ p ∈ S, ∃ r, ∀ x ∈ Ico n (n + N), x ≡ r [MOD p] → p ∣ F x) →
      (∀ p ∈ S, (#{x ∈ Ico n (n + N) | p ∣ F x} : ℝ) ≤ 6 * N / p) →
      ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1 / 12 →
      ((∃ f : ℕ → ℝ, IsCertificate B n N (fun x => ∀ p ∈ S, ¬ p ∣ F x) f ∧
          DependsOnlyOnResidues T f) ↔ ∀ p ∈ S, ∃ q ∈ T, p ∣ q) := by
  intro B N n S T F hB hN hT hS hper hroot hcap hsum
  constructor
  · rintro ⟨f, hcert, hdep⟩ p hp
    obtain ⟨r, hr⟩ := hroot p hp
    have hpB := (hS p hp).2
    refine necessary_moduli B N n T _ f hB hN hT hcert hdep p r (hS p hp).1 ?_ ?_
    · nlinarith [Nat.mul_le_mul_left (4 * B ^ 2) hpB]
    · intro x hx hxr hΘ
      exact hΘ p hp (hr x hx hxr)
  · intro hcover
    let ind : ℕ → ℕ → ℝ := fun p x => if p ∣ F x then 1 else 0
    have hind : ∀ p ∈ S, ResidueTest B 1 (ind p) := by
      intro p hp
      refine residueTest_of_periodic (q := p) (mem_Icc.2 ⟨(hS p hp).1.one_lt.le, (hS p hp).2⟩)
        fun x => ?_
      simp only [ind, hper p hp (x + p) x (Nat.add_mod_right x p)]
    refine ⟨fun x => 1 - ∑ p ∈ S, ind p x, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h1 : ResidueTest B 1 (fun _ => (1 : ℝ)) := ResidueTest.const (mem_Icc.2 ⟨le_rfl, hB⟩) 1
      have h3 := ResidueTest.add h1 (ResidueTest.smul (-1) (residueTest_sum hB S ind hind))
      have e : (fun x => (1 : ℝ) + -1 * ∑ p ∈ S, ind p x) = fun x => 1 - ∑ p ∈ S, ind p x :=
        funext fun x => by ring
      rwa [e] at h3
    · intro x _ hΘ
      push Not at hΘ
      obtain ⟨p, hp, hpd⟩ := hΘ
      have hnn : ∀ p' ∈ S, 0 ≤ ind p' x := fun p' _ => by
        simp only [ind]
        split_ifs <;> norm_num
      have h1 := single_le_sum hnn hp
      have h2 : ind p x = 1 := by simp only [ind, ite_eq_left hpd]
      linarith
    · have hB3 : (1 : ℝ) ≤ B := by exact_mod_cast hB
      have hNR : 4 * (B : ℝ) ^ 3 ≤ N := by exact_mod_cast hN
      have hNpos : (0 : ℝ) < N := by nlinarith [pow_pos (by linarith : (0 : ℝ) < B) 3]
      rw [sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one,
        sum_comm]
      have hc : ∀ p ∈ S, ∑ x ∈ Ico n (n + N), ind p x ≤ 6 * N / p := fun p hp => by
        simp only [ind]
        rw [sum_boole]
        exact hcap p hp
      have h2 : ∑ p ∈ S, ∑ x ∈ Ico n (n + N), ind p x ≤ (N : ℝ) / 2 := by
        calc ∑ p ∈ S, ∑ x ∈ Ico n (n + N), ind p x ≤ ∑ p ∈ S, 6 * (N : ℝ) / p := sum_le_sum hc
          _ = 6 * N * ∑ p ∈ S, (p : ℝ)⁻¹ := by
            rw [mul_sum]
            exact sum_congr rfl fun p _ => by ring
          _ ≤ 6 * N * (1 / 12) := by gcongr
          _ = N / 2 := by ring
      linarith
    · intro x y hxy
      simp only
      congr 1
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨q, hqT, hpq⟩ := hcover p hp
      have hm : x ≡ y [MOD p] := Nat.ModEq.of_dvd hpq (hxy q hqT)
      simp only [ind, hper p hp x y hm]

theorem card_le_of_necessary_moduli :
    ∀ (B N n : ℕ) (S T : Finset ℕ) (Θ : ℕ → Prop) (f : ℕ → ℝ), 1 ≤ B → 4 * B ^ 3 ≤ N →
      T ⊆ Icc 1 B → IsCertificate B n N Θ f → DependsOnlyOnResidues T f →
      (∀ p ∈ S, p.Prime ∧ 4 * B ^ 2 * p ≤ N ∧
        ∃ r, ∀ x ∈ Ico n (n + N), x ≡ r [MOD p] → ¬ Θ x) →
      (∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → B < p * p') → #S ≤ #T := by
  intro B N n S T Θ f hB hN hT hf hres hS hsep
  have key : ∀ p ∈ S, ∃ q ∈ T, p ∣ q := by
    intro p hp
    obtain ⟨hpp, hpN, r, hr⟩ := hS p hp
    exact necessary_moduli B N n T Θ f hB hN hT hf hres p r hpp hpN hr
  choose! g hgT hgd using key
  refine card_le_card_of_injOn g (fun p hp => hgT p hp) ?_
  intro p hp p' hp' heq
  by_contra hne
  have hq := hgT p hp
  have hqB := (mem_Icc.1 (hT hq)).2
  have hq1 := (mem_Icc.1 (hT hq)).1
  have hcop : Nat.Coprime p p' := (Nat.coprime_primes (hS p hp).1 (hS p' hp').1).2 hne
  have hp'd : p' ∣ g p := by
    rw [heq]
    exact hgd p' hp'
  have hdvd : p * p' ∣ g p := hcop.mul_dvd_of_dvd_of_dvd (hgd p hp) hp'd
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hlt := hsep p hp p' hp' hne
  omega

theorem certificate_moduli : Statements.CertificateModuli :=
  ⟨not_isCertificate_of_coprime, necessary_moduli, card_le_of_necessary_moduli,
    sieving_moduli_characterisation⟩

end B0101
