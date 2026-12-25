module

public import B0116.Statements.Main
public import Mathlib.Data.Int.Order.Lemmas

@[expose] public section

namespace B0116

open Finset

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_rationalHeight_set (a : ZMod p) :
    p ∈ {L : ℕ | ∃ u v : ℤ, (v : ZMod p) ≠ 0 ∧ (u : ZMod p) = a * v ∧ u.natAbs ≤ L ∧
      v.natAbs ≤ L} := by
  refine ⟨(a.val : ℤ), 1, ?_, ?_, ?_, ?_⟩
  · rw [Int.cast_one]
    exact one_ne_zero
  · rw [Int.cast_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.natAbs_natCast]
    exact (ZMod.val_lt a).le
  · rw [Int.natAbs_one]
    exact hp.out.one_lt.le

theorem exists_rationalHeight_rep (a : ZMod p) :
    ∃ u v : ℤ, (v : ZMod p) ≠ 0 ∧ (u : ZMod p) = a * v ∧ u.natAbs ≤ rationalHeight p a ∧
      v.natAbs ≤ rationalHeight p a :=
  Nat.sInf_mem ⟨p, mem_rationalHeight_set a⟩

omit hp in
theorem rationalHeight_le {a : ZMod p} {u v : ℤ} (hv : (v : ZMod p) ≠ 0)
    (huv : (u : ZMod p) = a * v) : rationalHeight p a ≤ max u.natAbs v.natAbs :=
  Nat.sInf_le ⟨u, v, hv, huv, le_max_left _ _, le_max_right _ _⟩

theorem rationalHeight_le_prime (a : ZMod p) : rationalHeight p a ≤ p :=
  Nat.sInf_le (mem_rationalHeight_set a)

theorem one_le_rationalHeight (a : ZMod p) : 1 ≤ rationalHeight p a := by
  obtain ⟨u, v, hv, -, -, hvL⟩ := exists_rationalHeight_rep a
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (by rw [Int.cast_zero])
  have := Int.natAbs_pos.2 hv0
  omega

theorem rationalHeight_le_sqrt_add_one (a : ZMod p) : rationalHeight p a ≤ Nat.sqrt p + 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · have hp2' : p = 2 := by omega
    have h := rationalHeight_le (a := a) (u := (a.val : ℤ)) (v := 1)
      (by rw [Int.cast_one]; exact one_ne_zero)
      (by rw [Int.cast_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val])
    have hval : a.val < p := ZMod.val_lt a
    rw [Int.natAbs_natCast, Int.natAbs_one] at h
    omega
  set n := Nat.sqrt p + 1 with hn
  have hnn : p < n * n := Nat.lt_succ_sqrt p
  have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hnp : n < p := by
    have h1 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    have h2 : 2 ≤ Nat.sqrt p ∨ Nat.sqrt p ≤ 1 := by omega
    rcases h2 with h2 | h2
    · nlinarith
    · omega
  set q := (p - 1) / n + 1 with hq
  have hqn : p ≤ n * q := by
    have h1 := Nat.div_add_mod (p - 1) n
    have h2 := Nat.mod_lt (p - 1) (by omega : 0 < n)
    have h3 : n * q = n * ((p - 1) / n) + n := by rw [hq]; ring
    have h4 : p - 1 + 1 = p := by omega
    linarith
  have hqle : q ≤ n := by
    have : (p - 1) / n < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    omega
  have hq0 : 0 < q := Nat.succ_pos _
  have hmaps : ∀ t ∈ range (n + 1), (a * (t : ZMod p)).val / q ∈ range n := by
    intro t _
    rw [mem_range, Nat.div_lt_iff_lt_mul hq0]
    have := ZMod.val_lt (a * (t : ZMod p))
    nlinarith
  obtain ⟨t, ht, t', ht', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : #(range n) < #(range (n + 1))) hmaps
  rw [mem_range] at ht ht'
  wlog hlt : t < t' generalizing t t'
  · exact this t' ht' t ht (Ne.symm hne) heq.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  set r := (a * (t : ZMod p)).val with hr
  set r' := (a * (t' : ZMod p)).val with hr'
  have hdiff : (r' : ℤ) - r < q ∧ (r : ℤ) - r' < q := by
    have h1 := Nat.div_add_mod r q
    have h2 := Nat.div_add_mod r' q
    have h3 := Nat.mod_lt r hq0
    have h4 := Nat.mod_lt r' hq0
    rw [heq] at h1
    constructor <;> omega
  have hv : (((t' : ℤ) - t : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h5 : (0 : ℤ) < (t' : ℤ) - t := by omega
    have h6 := Int.le_of_dvd h5 h0
    omega
  have huv : ((((r' : ℤ) - r) : ℤ) : ZMod p) = a * (((t' : ℤ) - t : ℤ) : ZMod p) := by
    push_cast
    rw [hr, hr', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have h := rationalHeight_le hv huv
  have hu : ((r' : ℤ) - r).natAbs ≤ n := by omega
  have hv' : ((t' : ℤ) - t).natAbs ≤ n := by omega
  exact h.trans (max_le hu hv')

theorem rationalHeight_le_of_lattice {a : ZMod p} {τ σ : ℤ} (h : (σ : ZMod p) = a * τ)
    (hne : τ ≠ 0 ∨ σ ≠ 0) : rationalHeight p a ≤ max τ.natAbs σ.natAbs := by
  by_cases hτ : (τ : ZMod p) = 0
  · have hσ : (σ : ZMod p) = 0 := by rw [h, hτ, mul_zero]
    have h1 : p ∣ τ.natAbs := Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd τ p).1 hτ)
    have h2 : p ∣ σ.natAbs := Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd σ p).1 hσ)
    have hL := rationalHeight_le_prime (p := p) a
    rcases hne with hne | hne
    · exact hL.trans ((Nat.le_of_dvd (Int.natAbs_pos.2 hne) h1).trans (le_max_left _ _))
    · exact hL.trans ((Nat.le_of_dvd (Int.natAbs_pos.2 hne) h2).trans (le_max_right _ _))
  · rw [max_comm]
    exact rationalHeight_le hτ h

theorem lattice_eq_mul {a : ZMod p} {u v : ℤ} (hv : (v : ZMod p) ≠ 0)
    (huv : (u : ZMod p) = a * v) (hu : u.natAbs ≤ rationalHeight p a)
    (hvL : v.natAbs ≤ rationalHeight p a) {τ σ : ℤ} (h : (σ : ZMod p) = a * τ)
    (hdet : v * σ = u * τ) : ∃ r : ℤ, τ = r * v ∧ σ = r * u := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (by rw [Int.cast_zero])
  set k := τ / v with hk
  set ρ := τ % v with hρ
  have hdiv : τ = v * k + ρ := (Int.mul_ediv_add_emod τ v).symm
  have hρ0 : 0 ≤ ρ := Int.emod_nonneg τ hv0
  have hρ1 : ρ < (v.natAbs : ℤ) := Int.emod_lt τ hv0
  have hlat : ((σ - k * u : ℤ) : ZMod p) = a * (ρ : ℤ) := by
    have e : ρ = τ - v * k := by omega
    rw [e]
    push_cast
    rw [h, huv]
    ring
  have hdet' : v * (σ - k * u) = u * ρ := by
    have e : ρ = τ - v * k := by omega
    rw [e]
    linear_combination hdet
  by_cases hρz : ρ = 0
  · have h0 : v * (σ - k * u) = 0 := by rw [hdet', hρz, mul_zero]
    have h1 : σ - k * u = 0 := (mul_eq_zero.1 h0).resolve_left hv0
    refine ⟨k, ?_, ?_⟩
    · rw [hdiv, hρz]
      ring
    · linarith
  · exfalso
    have hL := rationalHeight_le_of_lattice hlat (Or.inl hρz)
    have hρv : ρ.natAbs < v.natAbs := by
      have := Int.natAbs_of_nonneg hρ0
      omega
    have hσv : (σ - k * u).natAbs < rationalHeight p a := by
      have e := congrArg Int.natAbs hdet'
      rw [Int.natAbs_mul, Int.natAbs_mul] at e
      rcases Nat.eq_zero_or_pos u.natAbs with hu0 | hu0
      · rw [hu0, zero_mul] at e
        have := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hv0)
        have h3 : (σ - k * u).natAbs = 0 := by
          rcases Nat.eq_zero_or_pos (σ - k * u).natAbs with h4 | h4
          · exact h4
          · exfalso
            have := Nat.mul_pos this h4
            omega
        have := one_le_rationalHeight (p := p) a
        omega
      · have h3 : v.natAbs * (σ - k * u).natAbs < v.natAbs * u.natAbs := by
          rw [e, mul_comm v.natAbs]
          exact Nat.mul_lt_mul_of_pos_left hρv hu0
        have := Nat.lt_of_mul_lt_mul_left h3
        omega
    have := max_lt (hρv.trans_le hvL) hσv
    omega

end

end B0116
