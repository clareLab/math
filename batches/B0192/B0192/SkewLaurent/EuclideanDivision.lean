module

public import B0192.Hughes.Expansion
public import B0192.SkewLaurent.Denominator

@[expose] public section

namespace B0192.SkewLaurentPolynomial

variable {E : Type*} [DivisionRing E] {σ : RingAut E}

def HasWidth (p : SkewLaurentPolynomial E σ) (n : ℕ) : Prop :=
  ∃ l : ℤ, ∀ k, p.coeff k ≠ 0 → l ≤ k ∧ k ≤ l + n

theorem exists_width (p : SkewLaurentPolynomial E σ) : ∃ n, p.HasWidth n := by
  obtain ⟨l, h, hh⟩ := p.exists_bounds
  exact ⟨(h - l).toNat, l, fun k hk => by have := hh k hk; omega⟩

theorem coeff_mul_single (p : SkewLaurentPolynomial E σ) (a : E) (i k : ℤ) :
    (p * single a i).coeff k = p.coeff (k - i) * (σ ^ (k - i)) a := by
  rw [← coeff_toSeries, map_mul, toSeries_single, SkewLaurentSeries.coeff_mul_single,
    coeff_toSeries]

theorem exists_right_remainder {p : SkewLaurentPolynomial E σ} {n : ℕ} (hp : p.HasWidth n)
    (hn : ∀ m < n, ¬ p.HasWidth m) (hne : p ≠ 0) (b : SkewLaurentPolynomial E σ) :
    ∃ q, b - p * q = 0 ∨ ∃ m < n, (b - p * q).HasWidth m := by
  obtain ⟨l, hl⟩ := hp
  have hc : p.coeff (l + n) ≠ 0 := by
    intro hz
    by_cases h : n = 0
    · refine hne (ext fun k => ?_)
      rw [coeff_zero]
      by_contra hk
      have := hl k hk
      exact hk (by rw [show k = l + n by omega, hz])
    exact hn (n - 1) (by omega) ⟨l, fun k hk => by
      have := hl k hk
      have h' : k ≠ l + n := fun he => hk (he.symm ▸ hz)
      omega⟩
  obtain ⟨m, hm⟩ := b.exists_width
  induction m using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    by_cases hs : m < n
    · exact ⟨0, Or.inr ⟨_, hs, by simpa using hm⟩⟩
    obtain ⟨d, hd⟩ := hm
    let j := d + m - (l + n)
    let a := (σ ^ (l + (n : ℤ))).symm ((p.coeff (l + n))⁻¹ * b.coeff (d + m))
    let t : SkewLaurentPolynomial E σ := single a j
    let r := b - p * t
    have hr (k : ℤ) : r.coeff k = b.coeff k - p.coeff (k - j) * (σ ^ (k - j)) a := by
      change coeffAddMonoidHom k (b - p * single a j) = _
      rw [map_sub]
      exact congrArg (b.coeff k - ·) (coeff_mul_single p a j k)
    have htop : r.coeff (d + m) = 0 := by
      rw [hr, show d + (m : ℤ) - j = l + n by unfold j; omega]
      unfold a
      rw [RingEquiv.apply_symm_apply, mul_inv_cancel_left₀ hc, sub_self]
    have hb (k) (hk : r.coeff k ≠ 0) : d ≤ k ∧ k < d + m := by
      have h' : k ≠ d + m := fun e => hk (e.symm ▸ htop)
      by_cases h : b.coeff k ≠ 0
      · have := hd k h; omega
      have h₁ : p.coeff (k - j) ≠ 0 := fun he => hk (by rw [hr, not_ne_iff.mp h, he, zero_mul,
        sub_zero])
      have := hl _ h₁
      unfold j at this
      omega
    by_cases h0 : m = 0
    · refine ⟨t, Or.inl (ext fun k => ?_)⟩
      change r.coeff k = _
      rw [coeff_zero]
      by_contra hk
      have := hb k hk
      omega
    obtain ⟨q, hq⟩ := ih (m - 1) (by omega) r ⟨d, fun k hk => by have := hb k hk; omega⟩
    refine ⟨t + q, ?_⟩
    rw [mul_add, ← sub_sub]
    exact hq

end B0192.SkewLaurentPolynomial
