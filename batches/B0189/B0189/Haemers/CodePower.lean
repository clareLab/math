module

public import B0189.Haemers.Regularization

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open GraphClass Filter Topology

variable {G H : Graph} {m a : ℕ}

theorem classical_power_padding (hg : 0 < G.n)
    (hc : ClassicalCohomomorphism (edgeless m) (strongProduct (strongPower G a) H))
    (b l : ℕ) :
    ClassicalCohomomorphism (edgeless (m ^ b))
      (strongProduct (strongPower G (a * b + l)) (strongPower H b)) := by
  have ho := monotoneOrder (R := ClassicalCohomomorphism) (Or.inl rfl)
  have hr := compatible ho
  have hx : induced ClassicalCohomomorphism 1 (graphClass G) :=
    induced_of_rel (show ClassicalCohomomorphism (edgeless 1) G from
      ⟨fun _ => ⟨0, hg⟩, fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩)
  have hm : induced ClassicalCohomomorphism m (graphClass G ^ a * graphClass H) := by
    rw [← class_power]
    exact induced_of_rel hc
  have hb : induced ClassicalCohomomorphism ↑(m ^ b) ((graphClass G ^ a * graphClass H) ^ b) := by
    induction b with
    | zero => rw [pow_zero, pow_zero, Nat.cast_one]; exact hr.refl _
    | succ b ih =>
      rw [pow_succ, Nat.cast_mul, pow_succ]
      exact hr.product ih hm
  refine (induced_iff ho _ _).mp ?_
  change induced ClassicalCohomomorphism ↑(m ^ b)
    (graphClass (strongPower G (a * b + l)) * graphClass (strongPower H b))
  rw [class_power, class_power]
  exact SemiringOrder.rel_eq (hr.product hb (SemiringOrder.pow_lower hr hx l)) (mul_one _)
    (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem one_le_relativeCapacity (hg : 0 < G.n) :
    1 ≤ relativeCapacity ClassicalCohomomorphism haemersBound G := by
  rw [relativeCapacity_eq_classical G ClassicalCohomomorphism haemersBound
    (Or.inl rfl) (Or.inr rfl)]
  obtain ⟨φ, hφ, _, he⟩ := (relativeHaemers G).1.1
  rw [he]
  exact one_le_spectralPoint hφ hg

theorem exists_classicalCode_of_lt {t : ℝ} (ht : 0 ≤ t)
    (h : t < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    ∃ (a m : ℕ) (H : Graph), 0 < a ∧ 0 < H.n ∧
      ClassicalCohomomorphism (edgeless m) (strongProduct (strongPower G a) H) ∧
      t ^ a * haemersBound H < m := by
  obtain ⟨x, ⟨a, H, ha, hh, rfl⟩, hx⟩ := exists_lt_of_lt_csSup
    (relativeValues_nonempty ClassicalCohomomorphism haemersBound G) h
  have hpos := one_pos.trans_le (one_le_haemersBound hh)
  have hlt := pow_lt_pow_left₀ hx ht ha.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) ha.ne', lt_div_iff₀ hpos] at hlt
  exact ⟨a, _, H, ha, hh, independenceNumber_mem_of_bounds le_rfl
    (classical_le_quantum.trans quantum_le_idempotent) _, hlt⟩

theorem eventually_pow_lt_div {t x : ℝ} (ht : 1 ≤ t) (ha : 0 < a) (hx : t ^ a < x) :
    ∀ᶠ k : ℕ in Filter.atTop, t ^ k < x ^ (k / a) := by
  have hp := one_pos.trans_le ht
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (t ^ a)
    ((one_lt_div (pow_pos hp a)).mpr hx)
  filter_upwards [Filter.eventually_ge_atTop (a * b)] with k hk
  have he : b ≤ k / a := (Nat.le_div_iff_mul_le ha).mpr (by rwa [mul_comm])
  have hv := hb.trans_le (pow_le_pow_right₀ ((one_lt_div (pow_pos hp a)).mpr hx).le he)
  rw [div_pow, lt_div_iff₀ (pow_pos (pow_pos hp _) _), ← pow_mul, ← pow_add] at hv
  have hu : k ≤ a + a * (k / a) := by
    have := Nat.mod_add_div k a
    have := Nat.mod_lt k ha
    omega
  exact (pow_le_pow_right₀ ht hu).trans_lt hv

end B0189

end
