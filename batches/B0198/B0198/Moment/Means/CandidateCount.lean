module

public import B0198.Moment.Means.SpecifiedCubes
public import B0198.Arithmetic.PrimeIdealChebyshev
public import B0198.Arithmetic.PrimeSquares
public import B0198.Arithmetic.IdealLattice

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube

variable {D : Datum}

theorem card_primes_le (F : Type) [Field F] [NumberField F] (Y : ℝ) (hY : 0 ≤ Y) :
    ({p : PrimeIdeal F | primeNorm p ≤ Y}.ncard : ℝ) ≤ 2 * Module.finrank ℚ F * Y := by
  have hs : {p : PrimeIdeal F | primeNorm p ≤ Y} = ↑(primesUpTo F Y) :=
    Set.ext fun p => (mem_primesUpTo hY p).symm
  rw [hs, Set.ncard_coe_finset]
  have hc := primeIdeal_chebyshev F Y hY
  have hl : ∀ p ∈ primesUpTo F Y, Real.log 2 ≤ Real.log (primeNorm p) :=
    fun p _ => Real.log_le_log two_pos (primeNorm_two_le p)
  have hsum := Finset.card_nsmul_le_sum _ _ _ hl
  rw [nsmul_eq_mul] at hsum
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [h4] at hc
  have key : ((primesUpTo F Y).card : ℝ) * Real.log 2 ≤
      2 * Module.finrank ℚ F * Y * Real.log 2 := by
    linarith
  exact le_of_mul_le_mul_right key h2

theorem norm_lt_of_cell {Z ρ y : ℝ} {c : ℤ} (hZ : 0 < Z) (hρ : 1 < ρ) (hy : Z < y)
    (hc : ⌊Real.log (y / Z) / Real.log ρ⌋ = c) : y < Z * ρ ^ (c + 1) := by
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : Real.log (y / Z) / Real.log ρ < c + 1 := by
    have := Int.lt_floor_add_one (Real.log (y / Z) / Real.log ρ)
    rw [hc] at this
    exact_mod_cast this
  have h2 : Real.log (y / Z) < Real.log (ρ ^ (c + 1)) := by
    rw [Real.log_zpow, div_lt_iff₀ hl] at *
    push_cast
    linarith
  have hyZ : 0 < y / Z := div_pos (hZ.trans hy) hZ
  have h3 := (Real.log_lt_log_iff hyZ (zpow_pos (by linarith) _)).mp h2
  rwa [div_lt_iff₀ hZ, mul_comm] at h3

theorem candidates_subset (k X : ℕ) (e : GridRecord D k) :
    candidates D k X e ⊆ {p : PrimeIdeal D.F | primeNorm p ≤
      Real.exp (Real.log (Real.log X) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log X))) ^ (e.1 + 1)} := by
  intro p hp
  obtain ⟨-, hZ, hc, -⟩ := hp
  exact (norm_lt_of_cell (Real.exp_pos _) (by linarith [Real.exp_pos (-Real.log (Real.log X))])
    hZ hc).le

theorem candidates_finite (k X : ℕ) (e : GridRecord D k) : (candidates D k X e).Finite := by
  refine Set.Finite.subset ?_ (candidates_subset k X e)
  have hY : 0 ≤ Real.exp (Real.log (Real.log X) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log X))) ^ (e.1 + 1) :=
    (mul_pos (Real.exp_pos _) (zpow_pos (by positivity) _)).le
  rw [show {p : PrimeIdeal D.F | primeNorm p ≤ _} = ↑(primesUpTo D.F _) from
    Set.ext fun p => (mem_primesUpTo hY p).symm]
  exact Finset.finite_toSet _

theorem ncard_candidates_le (k X : ℕ) (e : GridRecord D k) :
    (candidates D k X e).ncard ≤ paddedLength D X e.1 := by
  set Y := Real.exp (Real.log (Real.log X) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log X))) ^ (e.1 + 1) with hYdef
  have hY : 0 ≤ Y := (mul_pos (Real.exp_pos _) (zpow_pos (by positivity) _)).le
  have hfin : {p : PrimeIdeal D.F | primeNorm p ≤ Y}.Finite := by
    rw [show {p : PrimeIdeal D.F | primeNorm p ≤ Y} = ↑(primesUpTo D.F Y) from
      Set.ext fun p => (mem_primesUpTo hY p).symm]
    exact Finset.finite_toSet _
  have h1 := Set.ncard_le_ncard (candidates_subset k X e) hfin
  have h2 := card_primes_le D.F Y hY
  have h3 : ((candidates D k X e).ncard : ℝ) ≤ 2 * Module.finrank ℚ D.F * Y :=
    (Nat.cast_le.mpr h1).trans h2
  set w : ℤ := ⌈2 * (Module.finrank ℚ D.F : ℝ) * Real.exp (Real.log (Real.log X) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log X))) ^ (e.1 + 1)⌉ with hw
  have h3' : ((candidates D k X e).ncard : ℝ) ≤ 2 * (Module.finrank ℚ D.F : ℝ) *
      Real.exp (Real.log (Real.log X) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log X))) ^ (e.1 + 1) := by
    rw [hYdef] at h3
    linarith
  have h4 : ((candidates D k X e).ncard : ℤ) ≤ w := by
    have h := h3'.trans (Int.le_ceil (2 * (Module.finrank ℚ D.F : ℝ) *
      Real.exp (Real.log (Real.log X) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log X))) ^ (e.1 + 1)))
    rw [← hw] at h
    exact_mod_cast h
  have h5 : (candidates D k X e).ncard ≤ w.toNat := by
    have := h4.trans (Int.self_le_toNat w)
    exact_mod_cast this
  show _ ≤ max 1 w.toNat
  exact h5.trans (le_max_right 1 w.toNat)

theorem exists_padding (k X : ℕ) (e : GridRecord D k) : ∃ π, IsPaddingList D k X e π :=
  exists_paddingList (candidates_finite k X e) (ncard_candidates_le k X e)

end B0198.Moment.Means
