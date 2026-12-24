module

public import B0101.Statements.Main
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0101

open Finset

theorem periodic_add_mul {h : ℕ → ℝ} {d : ℕ} (hh : Function.Periodic h d) (y : ℕ) :
    ∀ k : ℕ, h (y + k * d) = h y
  | 0 => by simp
  | k + 1 => by
    rw [add_mul, one_mul, ← add_assoc, hh, periodic_add_mul hh y k]

theorem periodic_mod {h : ℕ → ℝ} {d : ℕ} (hh : Function.Periodic h d) (x : ℕ) :
    h (x % d) = h x := by
  conv_rhs => rw [← Nat.mod_add_div x d, mul_comm]
  exact (periodic_add_mul hh _ _).symm

theorem periodic_of_dvd {h : ℕ → ℝ} {d l : ℕ} (hh : Function.Periodic h d) (hdl : d ∣ l) :
    Function.Periodic h l := by
  obtain ⟨k, rfl⟩ := hdl
  intro x
  rw [mul_comm]
  exact periodic_add_mul hh x k

theorem sum_mul_periodic_eq (S : Finset ℕ) (w : ℕ → ℝ) {h : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hh : Function.Periodic h d) :
    ∑ x ∈ S, w x * h x = ∑ r ∈ range d, h r * ∑ x ∈ S with x ≡ r [MOD d], w x := by
  rw [← sum_fiberwise_of_maps_to (g := fun x => x % d) (t := range d)
    (fun x _ => mem_range.2 (Nat.mod_lt x hd))]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r % d = r := Nat.mod_eq_of_lt (mem_range.1 hr)
  rw [mul_sum]
  refine sum_congr (filter_congr fun x _ => ?_) fun x hx => ?_
  · change x % d = r ↔ x % d = r % d
    rw [hr']
  · have h1 : x % d = r % d := (mem_filter.1 hx).2
    rw [hr'] at h1
    rw [← periodic_mod hh x, h1, mul_comm]

theorem sum_mul_eq_of_reproduces {B : ℕ} {S T : Finset ℕ} {w : ℕ → ℝ}
    (hrep : Reproduces B S w T) {d : ℕ} {f : ℕ → ℝ} (hf : ResidueTest B d f) :
    ∀ h : ℕ → ℝ, Function.Periodic h d →
      ∑ x ∈ S, w x * (h x * f x) = ∑ x ∈ T, h x * f x := by
  induction hf with
  | @const d hd c =>
    intro h hh
    have hd0 : 0 < d := (mem_Icc.1 hd).1
    have e1 := sum_mul_periodic_eq S w hd0 hh
    have e2 := sum_mul_periodic_eq T (fun _ => 1) hd0 hh
    simp_rw [← mul_assoc]
    rw [← sum_mul, ← sum_mul, e1]
    simp only [one_mul] at e2
    rw [e2]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [hrep d hd r, sum_const, nsmul_eq_mul, mul_one]
  | @branch d q hq g hg ih =>
    intro h hh
    have hpoint : ∀ x, h x * g (x % q) x =
        ∑ r ∈ range q, (h x * if x % q = r then 1 else 0) * g r x := by
      intro x
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [sum_ite_eq]; simp [Nat.mod_lt x hq]
    have hper : ∀ r, Function.Periodic (fun x => h x * if x % q = r then 1 else 0)
        (Nat.lcm d q) := by
      intro r x
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_right d q
      have hmod : (x + Nat.lcm d q) % q = x % q := by
        rw [hk, Nat.add_mul_mod_self_left]
      simp only [hmod, periodic_of_dvd hh (Nat.dvd_lcm_left d q) x]
    simp_rw [hpoint, mul_sum]
    rw [sum_comm, sum_comm (s := T)]
    exact sum_congr rfl fun r hr => ih r (mem_range.1 hr) _ (hper r)
  | add _ _ ihf ihg =>
    intro h hh
    simp only [mul_add, sum_add_distrib, ihf h hh, ihg h hh]
  | @smul d c f _ ih =>
    intro h hh
    have e := ih h hh
    calc ∑ x ∈ S, w x * (h x * (c * f x)) = c * ∑ x ∈ S, w x * (h x * f x) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = c * ∑ x ∈ T, h x * f x := by rw [e]
      _ = ∑ x ∈ T, h x * (c * f x) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem tests_determined_by_residue_counts :
    ∀ (B : ℕ) (S T : Finset ℕ) (w : ℕ → ℝ), Reproduces B S w T →
      ∀ f : ℕ → ℝ, ResidueTest B 1 f → ∑ x ∈ S, w x * f x = ∑ x ∈ T, f x := by
  intro B S T w hrep f hf
  have e := sum_mul_eq_of_reproduces hrep hf (fun _ => 1) (fun _ => rfl)
  simpa using e

end B0101
