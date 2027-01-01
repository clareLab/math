module

public import B0199.Moment.Arith.Kummer
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.Arithmetic.Valuations

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField WithZero
  IsDedekindDomain.HeightOneSpectrum

variable (p : ℕ) [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem root_eq_of_sub_mem (P : Ideal (𝓞 L)) [P.IsPrime] (hp : (p : 𝓞 L) ∉ P)
    (a b : 𝓞 L) (ha : a ^ p = 1) (hb : b ^ p = 1) (h : b - a ∈ P) : b = a := by
  by_contra hab
  have hS : (∑ i ∈ Finset.range p, b ^ i * a ^ (p - 1 - i)) = 0 := by
    have e := Commute.geom_sum₂_mul (Commute.all b a) p
    rw [ha, hb, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hab)
  have hmk : Ideal.Quotient.mk P b = Ideal.Quotient.mk P a := Ideal.Quotient.eq.mpr h
  have e := congrArg (Ideal.Quotient.mk P) hS
  rw [map_sum, map_zero] at e
  simp only [map_mul, map_pow, hmk, ← pow_add] at e
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [show i + (p - 1 - i) = p - 1 by simp at hi; omega])] at e
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e
  have ha0 : Ideal.Quotient.mk P a ^ (p - 1) ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk P a ^ p = 1 := by rw [← map_pow, ha, map_one]
    rw [← Nat.sub_add_cancel (Fact.out : p.Prime).one_le, pow_succ, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hp0 : ((p : ℕ) : 𝓞 L ⧸ P) = 0 := (mul_eq_zero.mp e).resolve_right ha0
  apply hp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact hp0

omit [Fact p.Prime] in
theorem p_notMem_of_liesOver {K : Type} [Field K] [NumberField K] [Algebra K L]
    (Q : PrimeIdeal K) (hq : (p : 𝓞 K) ∉ Q.asIdeal) (P : Ideal (𝓞 L)) [P.LiesOver Q.asIdeal] :
    (p : 𝓞 L) ∉ P := by
  intro h
  apply hq
  rw [Ideal.mem_of_liesOver P Q.asIdeal, map_natCast]
  exact h

omit [NumberField F] in
theorem inertia_fixes_root_of_unity (P : Ideal (𝓞 L)) [P.IsPrime] (hp : (p : 𝓞 L) ∉ P)
    (τ : Gal(L/F)) (hτ : τ ∈ P.inertia Gal(L/F)) (ω : L) (hω : ω ^ p = 1) : τ ω = ω := by
  have hpos := (Fact.out : p.Prime).pos
  have inta : IsIntegral ℤ ω := IsIntegral.of_pow hpos (by rw [hω]; exact isIntegral_one)
  have hτω : (τ ω) ^ p = 1 := by rw [← map_pow, hω, map_one]
  have intb : IsIntegral ℤ (τ ω) := IsIntegral.of_pow hpos (by rw [hτω]; exact isIntegral_one)
  let a : 𝓞 L := ⟨ω, inta⟩
  let b : 𝓞 L := ⟨τ ω, intb⟩
  have hba : τ • a = b := RingOfIntegers.ext rfl
  have hmem : b - a ∈ P := by
    rw [← hba]
    exact Ideal.mem_inertia.mp hτ a
  have e := root_eq_of_sub_mem p P hp a b
    (RingOfIntegers.ext (by exact hω)) (RingOfIntegers.ext (by exact hτω)) hmem
  exact congrArg (fun z : 𝓞 L => (z : L)) e

omit [NumberField F] in
theorem inertia_fixes_unit_root {K : Type} [Field K] [NumberField K] [Algebra K L]
    (Q : PrimeIdeal K) (hq : (p : 𝓞 K) ∉ Q.asIdeal) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver Q.asIdeal] (τ : Gal(L/F)) (hτ : τ ∈ P.inertia Gal(L/F))
    (hK : ∀ z : K, τ (algebraMap K L z) = algebraMap K L z)
    (u : Kˣ) (hu : ord Q u = 0) (w : L) (hw : w ^ p = algebraMap K L u.val) :
    τ w = w := by
  have hpos := (Fact.out : p.Prime).pos
  have hpP := p_notMem_of_liesOver p Q hq P
  have hv : Q.valuation K u.val = 1 := by rw [ord_valuation, hu, neg_zero, exp_zero]
  obtain ⟨n, d, hnd⟩ := Q.exists_primeCompl_mul_eq_of_integer _ hv.le
  have hn : n ∉ Q.asIdeal := by
    rw [← valuation_eq_one_iff_notMem (K := K), ← hnd, map_mul, hv, one_mul,
      (valuation_eq_one_iff_notMem (K := K) Q).mpr d.property]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow hpos.ne', eq_comm, map_eq_zero_iff _ (algebraMap K L).injective] at hw
    exact u.ne_zero hw
  set dL := algebraMap K L (algebraMap (𝓞 K) K d.val)
  have hd0 : dL ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap K L).injective]
    intro h
    apply d.property
    rw [(map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mp h]
    exact Q.asIdeal.zero_mem
  set c := w * dL
  have hc : c ^ p = algebraMap K L (algebraMap (𝓞 K) K (n * d.val ^ (p - 1))) := by
    rw [mul_pow, hw, map_mul, map_pow, map_mul, map_pow, ← hnd, map_mul]
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have intc : IsIntegral ℤ c := IsIntegral.of_pow hpos (by
    rw [hc]
    exact (RingOfIntegers.isIntegral_coe _).algebraMap)
  let cO : 𝓞 L := ⟨c, intc⟩
  have hcO : cO ^ p = algebraMap (𝓞 K) (𝓞 L) (n * d.val ^ (p - 1)) :=
    RingOfIntegers.ext hc
  have hcP : cO ∉ P := by
    intro h
    have h' : algebraMap (𝓞 K) (𝓞 L) (n * d.val ^ (p - 1)) ∈ P := by
      rw [← hcO, ← Nat.sub_add_cancel hpos, pow_succ]
      exact Ideal.mul_mem_left _ _ h
    rw [← Ideal.mem_of_liesOver P Q.asIdeal] at h'
    rcases Ideal.IsPrime.mem_or_mem inferInstance h' with h1 | h1
    · exact hn h1
    · exact d.property (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h1)
  have hτc : τ c ^ p = c ^ p := by
    rw [← map_pow, hc, hK]
  set ρ := τ c / c
  have hc0 : c ≠ 0 := mul_ne_zero hw0 hd0
  have hρ : ρ ^ p = 1 := by rw [div_pow, hτc, div_self (pow_ne_zero _ hc0)]
  have intρ : IsIntegral ℤ ρ := IsIntegral.of_pow hpos (by rw [hρ]; exact isIntegral_one)
  let ρO : 𝓞 L := ⟨ρ, intρ⟩
  have hτcO : τ • cO = ρO * cO := RingOfIntegers.ext (by
    change τ c = ρ * c
    rw [div_mul_cancel₀ _ hc0])
  have hmem : (ρO - 1) * cO ∈ P := by
    rw [sub_mul, one_mul, ← hτcO]
    exact Ideal.mem_inertia.mp hτ cO
  have hρP : ρO - 1 ∈ P :=
    (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_right hcP
  have hρ1 : ρO = 1 := root_eq_of_sub_mem p P hpP 1 ρO
    (one_pow _) (RingOfIntegers.ext (by exact hρ)) hρP
  have hρ1' : ρ = 1 := congrArg (fun z : 𝓞 L => (z : L)) hρ1
  have hτc' : τ c = c := by
    rw [← div_eq_one_iff_eq hc0]
    exact hρ1'
  have hτd : τ dL = dL := hK _
  rw [map_mul, hτd] at hτc'
  exact mul_right_cancel₀ hd0 hτc'

omit [NumberField F] in
theorem inertia_fixes_root_of_dvd {K : Type} [Field K] [NumberField K] [Algebra K L]
    (Q : PrimeIdeal K) (hq : (p : 𝓞 K) ∉ Q.asIdeal) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver Q.asIdeal] (τ : Gal(L/F)) (hτ : τ ∈ P.inertia Gal(L/F))
    (hK : ∀ z : K, τ (algebraMap K L z) = algebraMap K L z)
    (a : Kˣ) (ha : (p : ℤ) ∣ ord Q a) (w : L) (hw : w ^ p = algebraMap K L a.val) :
    τ w = w := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨π, hπ⟩ := Q.valuation_exists_uniformizer K
  have nπ : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact exp_ne_zero hπ.symm
  let b := Units.mk0 π nπ
  have hb : ord Q b = 1 := by
    have e := ord_valuation Q b
    change Q.valuation K π = _ at e
    rwa [hπ, exp_inj, neg_inj, eq_comm] at e
  let u : Kˣ := a * (b ^ k)⁻¹ ^ p
  have hu : ord Q u = 0 := by
    have e : ord Q u = ord Q a - p * (k * ord Q b) := by
      simp only [u, ord, map_mul, map_inv, map_pow, map_zpow, toAdd_mul, toAdd_inv, toAdd_pow,
        toAdd_zpow, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e, hb, hk]
    ring
  have hπL : algebraMap K L π ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr nπ
  set z := w * (algebraMap K L π ^ k)⁻¹ with hz
  have hzp : z ^ p = algebraMap K L u.val := by
    simp only [hz, u, b, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, map_mul, map_pow, map_inv₀, map_zpow₀]
    rw [mul_pow, hw, ← zpow_natCast]
  have hτz := inertia_fixes_unit_root p Q hq P τ hτ hK u hu z hzp
  have hτπ : τ (algebraMap K L π ^ k)⁻¹ = (algebraMap K L π ^ k)⁻¹ := by
    rw [map_inv₀, map_zpow₀, hK]
  rw [hz, map_mul, hτπ] at hτz
  exact mul_right_cancel₀ (inv_ne_zero (zpow_ne_zero _ hπL)) hτz

end B0199.Moment.Arith
