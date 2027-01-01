module

public import B0199.Moment.Arith.Conditions
public import B0198.Arithmetic.PrimeIdealChebyshev
public import B0198.Arithmetic.PrimeLogSum
public import B0198.Arithmetic.IdealLattice
public import B0198.Arithmetic.LocalMass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem setNorm_pos (h : Finset (PrimeIdeal F)) : 0 < setNorm h :=
  Finset.prod_pos fun q _ => primeNorm_pos q

theorem one_le_primeNorm' (q : PrimeIdeal F) : 1 ≤ primeNorm q := by
  have h : Ideal.absNorm q.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact q.ne_bot
  unfold primeNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem one_le_setNorm (h : Finset (PrimeIdeal F)) : 1 ≤ setNorm h :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun q _ => one_le_primeNorm' q

theorem setNorm_erase {h : Finset (PrimeIdeal F)} {q : PrimeIdeal F} (hq : q ∈ h) :
    setNorm h = primeNorm q * setNorm (h.erase q) :=
  (Finset.mul_prod_erase h _ hq).symm

theorem setNorm_union {s t : Finset (PrimeIdeal F)} (hst : Disjoint s t) :
    setNorm (s ∪ t) = setNorm s * setNorm t :=
  Finset.prod_union hst

theorem setNorm_mono {s t : Finset (PrimeIdeal F)} (hst : s ⊆ t) : setNorm s ≤ setNorm t := by
  have e : setNorm t = setNorm (t \ s) * setNorm s := (Finset.prod_sdiff hst).symm
  rw [e]
  exact le_mul_of_one_le_left (setNorm_pos s).le (one_le_setNorm _)

theorem primeNorm_le_setNorm {h : Finset (PrimeIdeal F)} {q : PrimeIdeal F} (hq : q ∈ h) :
    primeNorm q ≤ setNorm h := by
  have := setNorm_mono (Finset.singleton_subset_iff.mpr hq)
  rwa [setNorm, Finset.prod_singleton] at this

theorem sum_filter_powerset_le (P : Finset (PrimeIdeal F)) (w : PrimeIdeal F → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hw0 : ∀ q, 0 ≤ w q) (hwA : ∀ q, w q ≤ A) {y : ℝ} (hy : 1 < y) :
    ∑ h ∈ P.powerset with setNorm h ≤ y, ∏ q ∈ h, w q ≤
      (A * (Module.finrank ℚ F * Real.log 4) + 1) * y / Real.log y *
        ∏ q ∈ P, (1 + w q / primeNorm q) := by
  classical
  set T := P.powerset.filter (fun h => setNorm h ≤ y) with hT
  have hy0 : 0 < y := one_pos.trans hy
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hc0 : 0 ≤ (Module.finrank ℚ F : ℝ) * Real.log 4 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hW0 : ∀ h : Finset (PrimeIdeal F), 0 ≤ ∏ q ∈ h, w q :=
    fun h => Finset.prod_nonneg fun q _ => hw0 q
  have hstep : ∀ h ∈ T, (∏ r ∈ h, w r) * Real.log y ≤
      ∑ q ∈ h, w q * Real.log (primeNorm q) * ∏ r ∈ h.erase q, w r +
        y * ((∏ r ∈ h, w r) / setNorm h) := by
    intro h _
    have hN := setNorm_pos h
    have e1 : Real.log y = Real.log (setNorm h) + Real.log (y / setNorm h) := by
      rw [Real.log_div hy0.ne' hN.ne']
      ring
    have e2 : Real.log (setNorm h) = ∑ q ∈ h, Real.log (primeNorm q) :=
      Real.log_prod fun q _ => (primeNorm_pos q).ne'
    have e3 : (∏ r ∈ h, w r) * ∑ q ∈ h, Real.log (primeNorm q) =
        ∑ q ∈ h, w q * Real.log (primeNorm q) * ∏ r ∈ h.erase q, w r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.mul_prod_erase h w hq]
      ring
    have e4 : Real.log (y / setNorm h) ≤ y / setNorm h :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have e5 : (∏ r ∈ h, w r) * Real.log (y / setNorm h) ≤ (∏ r ∈ h, w r) * (y / setNorm h) :=
      mul_le_mul_of_nonneg_left e4 (hW0 h)
    have e6 : (∏ r ∈ h, w r) * (y / setNorm h) = y * ((∏ r ∈ h, w r) / setNorm h) := by ring
    rw [e1, e2, mul_add, e3]
    linarith
  have hre : ∑ h ∈ T, ∑ q ∈ h, w q * Real.log (primeNorm q) * ∏ r ∈ h.erase q, w r ≤
      ∑ h ∈ T, ∑ q ∈ primesUpTo F (y / setNorm h),
        w q * Real.log (primeNorm q) * ∏ r ∈ h, w r := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    let g : (Σ _ : Finset (PrimeIdeal F), PrimeIdeal F) →
        (Σ _ : Finset (PrimeIdeal F), PrimeIdeal F) := fun x => ⟨x.1.erase x.2, x.2⟩
    have hinj : Set.InjOn g ↑(T.sigma fun h => h) := by
      rintro ⟨h₁, q₁⟩ hx₁ ⟨h₂, q₂⟩ hx₂ e
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
      simp only [g, Sigma.mk.injEq, heq_eq_eq] at e
      obtain ⟨e1, rfl⟩ := e
      have : h₁ = h₂ := by
        rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, e1]
      subst this
      rfl
    have himg : (T.sigma fun h => h).image g ⊆
        T.sigma fun h => primesUpTo F (y / setNorm h) := by
      intro x hx
      obtain ⟨⟨h, q⟩, hx', rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_sigma] at hx' ⊢
      obtain ⟨hhT, hq⟩ := hx'
      rw [hT, Finset.mem_filter, Finset.mem_powerset] at hhT
      have he := setNorm_erase hq
      have hpos := setNorm_pos (h.erase q)
      refine ⟨?_, ?_⟩
      · rw [hT, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨(Finset.erase_subset q h).trans hhT.1,
          (setNorm_mono (Finset.erase_subset q h)).trans hhT.2⟩
      · rw [mem_primesUpTo (by positivity), le_div_iff₀ hpos, ← he]
        exact hhT.2
    calc ∑ x ∈ T.sigma (fun h => h), w x.2 * Real.log (primeNorm x.2) * ∏ r ∈ x.1.erase x.2, w r
        = ∑ x ∈ (T.sigma fun h => h).image g,
            w x.2 * Real.log (primeNorm x.2) * ∏ r ∈ x.1, w r := by
          rw [Finset.sum_image hinj]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ =>
          mul_nonneg (mul_nonneg (hw0 x.2) (primeLog_nonneg x.2)) (hW0 x.1)
  have hcheb : ∀ h ∈ T, ∑ q ∈ primesUpTo F (y / setNorm h),
      w q * Real.log (primeNorm q) * ∏ r ∈ h, w r ≤
        A * ((Module.finrank ℚ F : ℝ) * Real.log 4) * y * ((∏ r ∈ h, w r) / setNorm h) := by
    intro h _
    have hN := setNorm_pos h
    have hX : 0 ≤ y / setNorm h := by positivity
    have hch := primeIdeal_chebyshev F (y / setNorm h) hX
    have hsum : ∑ q ∈ primesUpTo F (y / setNorm h), w q * Real.log (primeNorm q) ≤
        A * ∑ q ∈ primesUpTo F (y / setNorm h), Real.log (primeNorm q) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hwA q) (primeLog_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left hch hA
    rw [← Finset.sum_mul]
    calc (∑ q ∈ primesUpTo F (y / setNorm h), w q * Real.log (primeNorm q)) * ∏ r ∈ h, w r
        ≤ (A * ((Module.finrank ℚ F : ℝ) * Real.log 4 * (y / setNorm h))) * ∏ r ∈ h, w r :=
          mul_le_mul_of_nonneg_right (hsum.trans h2) (hW0 h)
      _ = _ := by ring
  have hprod : ∑ h ∈ T, (∏ r ∈ h, w r) / setNorm h ≤ ∏ q ∈ P, (1 + w q / primeNorm q) := by
    rw [Finset.prod_one_add]
    calc ∑ h ∈ T, (∏ r ∈ h, w r) / setNorm h = ∑ h ∈ T, ∏ r ∈ h, w r / primeNorm r := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [setNorm, Finset.prod_div_distrib]
      _ ≤ ∑ h ∈ P.powerset, ∏ r ∈ h, w r / primeNorm r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ =>
            Finset.prod_nonneg fun r _ => div_nonneg (hw0 r) (primeNorm_pos r).le
  have hlin : ∑ h ∈ T, A * ((Module.finrank ℚ F : ℝ) * Real.log 4) * y *
      ((∏ r ∈ h, w r) / setNorm h) = A * ((Module.finrank ℚ F : ℝ) * Real.log 4) * y *
        ∑ h ∈ T, (∏ r ∈ h, w r) / setNorm h := by
    rw [Finset.mul_sum]
  have hmain : (∑ h ∈ T, ∏ r ∈ h, w r) * Real.log y ≤
      (A * ((Module.finrank ℚ F : ℝ) * Real.log 4) + 1) * y * ∏ q ∈ P, (1 + w q / primeNorm q) := by
    rw [Finset.sum_mul]
    have s1 := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at s1
    have s2 := Finset.sum_le_sum hcheb
    rw [hlin] at s2
    have hk : 0 ≤ (A * ((Module.finrank ℚ F : ℝ) * Real.log 4) + 1) * y :=
      mul_nonneg (add_nonneg (mul_nonneg hA hc0) zero_le_one) hy0.le
    have s3 := mul_le_mul_of_nonneg_left hprod hk
    linear_combination s1 + hre + s2 + s3
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  exact hmain

end B0199.Moment.Arith
