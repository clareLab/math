module

public import B0193.Algebra.TorsionHeight
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

public section

namespace B0193

open Filter

theorem eventually_product_ne_one {S : Type} [CommRing S] [IsDomain S]
    (x y : S) (p : ℕ) (hp : 0 < p) (h : x ≠ 1 ∨ ∀ k : ℕ, 0 < k → y ^ k ≠ 1) :
    ∀ᶠ n : ℕ in atTop, x * y ^ (p * n.factorial) ≠ 1 := by
  by_cases ht : ∃ k : ℕ, 0 < k ∧ y ^ k = 1
  · obtain ⟨k, hk, he⟩ := ht
    have hx := h.resolve_right fun hy => hy k hk he
    filter_upwards [eventually_ge_atTop k] with n hn
    obtain ⟨t, hnt⟩ := dvd_mul_of_dvd_right (Nat.dvd_factorial hk hn) p
    rw [hnt, pow_mul, he, one_pow, mul_one]
    exact hx
  by_cases hex : ∃ m : ℕ, x * y ^ m = 1
  · obtain ⟨m, hm⟩ := hex
    filter_upwards [eventually_gt_atTop m] with n hn
    have hl := hn.trans_le (n.self_le_factorial.trans (Nat.le_mul_of_pos_left _ hp))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hl
    rw [hk, add_assoc, pow_add, ← mul_assoc, hm, one_mul]
    exact fun he => ht ⟨_, Nat.succ_pos k, he⟩
  · exact Eventually.of_forall fun _ he => hex ⟨_, he⟩

theorem generatorProduct_add (p : ℕ) [Fact p.Prime] {d : ℕ} (i l : Fin d)
    (a : Fin d → ℕ) (b : ℕ) :
    generatorProduct p i (fun j => a j + if l = j then b else 0) =
      generatorProduct p i a * (1 + MvPowerSeries.X l) ^ (p * b) := by
  unfold generatorProduct
  simp only [Nat.mul_add, pow_add, Finset.prod_mul_distrib, mul_assoc]
  have he (j : Fin d) :
      (1 + MvPowerSeries.X j : Series p d) ^ (p * if l = j then b else 0) =
        if l = j then (1 + MvPowerSeries.X j) ^ (p * b) else 1 := by
    split <;> simp
  simp only [he, Finset.prod_ite_eq, Finset.mem_univ, ite_true]

theorem exists_generator_avoiding (p d : ℕ) [hp : Fact p.Prime]
    (s : Set (Ideal (Series p d))) (hs : s.Finite) (i : Fin d)
    (h : ∀ P ∈ s, P.IsPrime ∧
      (P.height < d ∨ ((p : Series p d) ∈ P ∧ P.height < (d : ENat) + 1))) :
    ∃ a : Fin d → ℕ, ∀ P ∈ s, generatorProduct p i a - 1 ∉ P := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert P s _ hs ih =>
    obtain ⟨a, ha⟩ := ih (fun Q hQ => h Q (Set.mem_insert_of_mem _ hQ))
    obtain ⟨hP, hht⟩ := h P (Set.mem_insert _ _)
    have hex : ∃ l : Fin d, ∀ k : ℕ, 0 < k →
        (1 + MvPowerSeries.X l : Series p d) ^ k - 1 ∉ P := by
      by_contra! hh
      obtain ⟨h₁, h₂⟩ := height_of_torsion p d P hh
      exact hht.elim h₁.not_gt fun e => (h₂ e.1).not_gt e.2
    obtain ⟨l, hl⟩ := hex
    let b := fun (n : ℕ) (j : Fin d) => a j + if l = j then n.factorial else 0
    have hb : ∀ᶠ n in atTop, ∀ Q ∈ insert P s, generatorProduct p i (b n) - 1 ∉ Q := by
      rw [eventually_all_finite (hs.insert P)]
      intro Q hQ
      have := (h Q hQ).1
      let π := Ideal.Quotient.mk Q
      let x := π (generatorProduct p i a)
      let y := π (1 + MvPowerSeries.X l)
      have hd : x ≠ 1 ∨ ∀ k : ℕ, 0 < k → y ^ k ≠ 1 := by
        rcases Set.mem_insert_iff.mp hQ with e | e
        · right
          intro k hk he
          apply hl k hk
          rw [← e, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one]
          exact sub_eq_zero.mpr he
        · left
          intro he
          apply ha Q e
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
          exact sub_eq_zero.mpr he
      filter_upwards [eventually_product_ne_one x y p hp.out.pos hd] with n hn
      intro he
      apply hn
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at he
      unfold b at he
      rwa [generatorProduct_add, map_mul, map_pow] at he
    obtain ⟨n, hn⟩ := hb.exists
    exact ⟨b n, hn⟩

end B0193
