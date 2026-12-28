module

public import B0176.Valuation.RationalExample
public import Mathlib.Algebra.Group.Submonoid.BigOperators

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u v

section Valued

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))

theorem toPowerSeries_ofPowerSeries_unit {B : Type*} [CommRing B] (p : PowerSeries B) :
    Series.toPowerSeries (Series.ofPowerSeries () p) = p :=
  Series.restrictToLetter_ofPowerSeries () p

theorem toPowerSeries_C {B : Type*} [CommRing B] (b : B) :
    Series.toPowerSeries (Series.C b : Series B Unit) = PowerSeries.C b := by
  refine PowerSeries.ext fun n => ?_
  refine (PowerSeries.coeff_mk n fun n => (Series.C b : Series B Unit).coeff
    (List.replicate n ())).trans ?_
  rw [Series.coeff_C, PowerSeries.coeff_C, List.length_replicate]

theorem nsmul_le_val_coeff_zero_of_mul_eq {a c : K} (ha : a ≠ 0) (haV : a ∈ integer v)
    (hc : 0 ≤ v c) (hc0 : c ≠ 0) (e : ℕ → integer v)
    (he : ∀ k, (e k : K) = a * (c ^ (k * k))⁻¹) (g h : PowerSeries (integer v))
    (hgh : PowerSeries.mk e * g = PowerSeries.C ⟨a, haV⟩ * h) (m : ℕ) :
    m • v c ≤ v ((PowerSeries.coeff 0 g : integer v) : K) := by
  have hgh' : Series.ofPowerSeries () (PowerSeries.mk e) * Series.toPowerSeries.symm g =
      Series.C ⟨a, haV⟩ * Series.toPowerSeries.symm h := by
    apply Series.toPowerSeries.injective
    rw [map_mul, map_mul, toPowerSeries_ofPowerSeries_unit, toPowerSeries_C,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hgh]
  exact le_val_of_mul_eq v () ha haV hc hc0 e he _ _ hgh' m

theorem mul_inv_pow_mem_integer {c : K} (hcTop : v c ≠ ⊤) (hc0 : c ≠ 0) {b : K} {N : ℕ}
    (hb : N • v c ≤ v b) : b * (c ^ N)⁻¹ ∈ integer v := by
  show 0 ≤ v (b * (c ^ N)⁻¹)
  refine nonneg_of_le_mul v (y := c ^ N) ?_ ?_
  · rw [v.map_pow]
    exact nsmul_ne_top hcTop _
  · rw [inv_mul_cancel_right₀ (pow_ne_zero _ hc0), v.map_pow]
    exact hb

theorem not_weakDimensionLETwo_and_not_isSylvesterDomain {a c : K} (ha : a ≠ 0) (hc : 0 < v c)
    (hac : ∀ n : ℕ, n • v c < v a)
    (hprod : ∀ x y : K, (∀ m : ℕ, m • v c ≤ v x) → (∀ m : ℕ, m • v c ≤ v y) →
      v a < v (x * y)) :
    ¬ WeakDimensionLETwo (PowerSeries (integer v)) ∧
      ¬ IsSylvesterDomain (PowerSeries (integer v)) := by
  have hca : v c < v a := by simpa using hac 1
  have hcTop : v c ≠ ⊤ := ne_top_of_lt hca
  have hc0 : c ≠ 0 := (v.ne_top_iff).mp hcTop
  have hac' : ∀ m : ℕ, m • v c ≤ v a := fun m => (hac m).le
  have haV : a ∈ integer v := by
    show 0 ≤ v a
    simpa using hac' 0
  have haTop : v a ≠ ⊤ := (v.ne_top_iff).mpr ha
  set aV : integer v := ⟨a, haV⟩ with haVdef
  let e : ℕ → integer v := fun k => ⟨a * (c ^ (k * k))⁻¹,
    mul_inv_pow_mem_integer v hcTop hc0 (hac' _)⟩
  let e₂ : ℕ → integer v := fun n => ⟨∑ i ∈ range (n + 1),
    a * (c ^ (i * i + (n - i) * (n - i)))⁻¹,
    sum_mem fun i _ => mul_inv_pow_mem_integer v hcTop hc0 (hac' _)⟩
  set E := PowerSeries.mk e with hE
  set E₂ := PowerSeries.mk e₂ with hE₂
  have hcoeffE : ∀ k, ((PowerSeries.coeff k E : integer v) : K) = a * (c ^ (k * k))⁻¹ :=
    fun k => by rw [hE, PowerSeries.coeff_mk]
  have hcoeffE₂ : ∀ n, ((PowerSeries.coeff n E₂ : integer v) : K) =
      ∑ i ∈ range (n + 1), a * (c ^ (i * i + (n - i) * (n - i)))⁻¹ :=
    fun n => by rw [hE₂, PowerSeries.coeff_mk]
  have hEE : E * E = PowerSeries.C aV * E₂ := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_C_mul]
    apply Subtype.ext
    show _ = a * ((PowerSeries.coeff n E₂ : integer v) : K)
    rw [coe_coeff_mul, hcoeffE₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeffE, hcoeffE, pow_add, mul_inv]
    ring
  have hbnd : ∀ g h : PowerSeries (integer v), E * g = PowerSeries.C aV * h →
      ∀ m : ℕ, m • v c ≤ v ((PowerSeries.coeff 0 g : integer v) : K) :=
    fun g h hgh m => nsmul_le_val_coeff_zero_of_mul_eq v ha haV hc.le hc0 e (fun _ => rfl) g h
      hgh m
  have hsum : ∀ {l : ℕ} (x y : Fin l → PowerSeries (integer v)),
      (∀ k, ∀ m : ℕ, m • v c ≤ v ((PowerSeries.coeff 0 (x k) : integer v) : K)) →
      (∀ k, ∀ m : ℕ, m • v c ≤ v ((PowerSeries.coeff 0 (y k) : integer v) : K)) →
      PowerSeries.C aV ≠ ∑ k, x k * y k := by
    intro l x y hx hy hxy
    have h0 : ((PowerSeries.coeff 0 (PowerSeries.C aV) : integer v) : K) =
        ((PowerSeries.coeff 0 (∑ k, x k * y k) : integer v) : K) := by rw [hxy]
    rw [PowerSeries.coeff_zero_C, map_sum, AddSubmonoidClass.coe_finsetSum] at h0
    have hlt : v a < v (∑ k, ((PowerSeries.coeff 0 (x k * y k) : integer v) : K)) :=
      v.map_lt_sum haTop fun k _ => by
        rw [coe_coeff_mul, Finset.sum_range_one, Nat.sub_zero]
        exact hprod _ _ (hx k) (hy k)
    rw [← h0] at hlt
    exact lt_irrefl _ hlt
  let Z : Mat (PowerSeries (integer v)) 2 2 := !![PowerSeries.C aV, E; E, E₂]
  constructor
  · intro hW
    let T : Mat (PowerSeries (integer v)) 1 2 := !![E, -PowerSeries.C aV]
    let R : Mat (PowerSeries (integer v)) 2 1 := !![-E; PowerSeries.C aV]
    have hTZ : T * Z = 0 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i
      fin_cases j
      · show E * PowerSeries.C aV + -PowerSeries.C aV * E = 0
        ring
      · show E * E + -PowerSeries.C aV * E₂ = 0
        linear_combination hEE
    have hZR : Z * R = 0 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · show PowerSeries.C aV * -E + E * PowerSeries.C aV = 0
        ring
      · show E * -E + E₂ * PowerSeries.C aV = 0
        linear_combination -hEE
    obtain ⟨l, U, D, hTU, hZUD, hDR⟩ := hW T 2 1 Z R hTZ hZR
    have hU : ∀ k, ∀ m : ℕ, m • v c ≤ v ((PowerSeries.coeff 0 (U 0 k) : integer v) : K) := by
      intro k
      have h1 : (T * U) 0 k = 0 := by rw [hTU, Matrix.zero_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
      have h2 : E * U 0 k + -PowerSeries.C aV * U 1 k = 0 := h1
      exact hbnd (U 0 k) (U 1 k) (by linear_combination h2)
    have hD : ∀ k, ∀ m : ℕ, m • v c ≤ v ((PowerSeries.coeff 0 (D k 0) : integer v) : K) := by
      intro k
      have h1 : (D * R) k 0 = 0 := by rw [hDR, Matrix.zero_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
      have h2 : D k 0 * -E + D k 1 * PowerSeries.C aV = 0 := h1
      exact hbnd (D k 0) (D k 1) (by linear_combination -h2)
    have h00 : PowerSeries.C aV = ∑ k, U 0 k * D k 0 := by
      have := congrFun (congrFun hZUD 0) 0
      rw [Matrix.mul_apply] at this
      exact this
    exact hsum _ _ hU hD h00
  · rintro ⟨-, hS⟩
    let P : Mat (PowerSeries (integer v)) 1 2 := !![-E, PowerSeries.C aV]
    have hPZ : P * Z = 0 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i
      fin_cases j
      · show -E * PowerSeries.C aV + PowerSeries.C aV * E = 0
        ring
      · show -E * E + PowerSeries.C aV * E₂ = 0
        linear_combination -hEE
    have hCa : PowerSeries.C aV ≠ 0 := by
      intro h0
      apply ha
      have := congrArg (fun z => ((PowerSeries.constantCoeff z : integer v) : K)) h0
      simpa [haVdef] using this
    have h1 : 1 ≤ innerRank P := one_le_innerRank (i := 0) (j := 1) hCa
    have h2 : 2 ≤ innerRank Z := by
      refine le_innerRank fun s P' Q' hPQ => ?_
      by_contra hs
      replace hs := not_le.mp hs
      interval_cases s
      · exact hCa (congrFun (congrFun (eq_zero_of_eq_mul_width_zero P' Q' hPQ) 0) 0)
      · have e' : ∀ i j, Z i j = P' i 0 * Q' 0 j := fun i j => by
          rw [hPQ, Matrix.mul_apply, Fin.sum_univ_one]
        have e00 : PowerSeries.C aV = P' 0 0 * Q' 0 0 := e' 0 0
        have e01 : E = P' 0 0 * Q' 0 1 := e' 0 1
        have e10 : E = P' 1 0 * Q' 0 0 := e' 1 0
        have hu := hbnd (P' 0 0) (P' 1 0) (by linear_combination P' 0 0 * e10 - P' 1 0 * e00)
        have hd := hbnd (Q' 0 0) (Q' 0 1) (by linear_combination Q' 0 0 * e01 - Q' 0 1 * e00)
        exact hsum (fun _ : Fin 1 => P' 0 0) (fun _ => Q' 0 0) (fun _ => hu) (fun _ => hd)
          (by rw [Fin.sum_univ_one]; exact e00)
    have := hS P Z hPZ
    omega

end Valued

section Hahn

theorem lex_nsmul_toLex (n : ℕ) :
    n • (toLex ((0 : ℤ), (1 : ℤ)) : ℤ ×ₗ ℤ) = toLex ((0 : ℤ), (n : ℤ)) := by
  show toLex (n • ((0 : ℤ), (1 : ℤ))) = toLex ((0 : ℤ), (n : ℤ))
  rw [Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one]

theorem one_le_fst_of_forall_nsmul_le {γ : ℤ ×ₗ ℤ}
    (h : ∀ m : ℕ, m • (toLex ((0 : ℤ), (1 : ℤ)) : ℤ ×ₗ ℤ) ≤ γ) : 1 ≤ (ofLex γ).1 := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hm := h ((ofLex γ).2.toNat + 1)
  rw [lex_nsmul_toLex, Prod.Lex.le_iff] at hm
  simp only [ofLex_toLex] at hm
  rcases hm with hm | ⟨hm1, hm2⟩
  · omega
  · have := Int.self_le_toNat (ofLex γ).2
    push_cast at hm2
    omega

theorem lexExample : Statements.LexExample.{u} := by
  intro k _ v
  let a : HahnSeries (ℤ ×ₗ ℤ) k := HahnSeries.single (toLex ((1 : ℤ), (0 : ℤ))) 1
  let c : HahnSeries (ℤ ×ₗ ℤ) k := HahnSeries.single (toLex ((0 : ℤ), (1 : ℤ))) 1
  have hva : v a = ((toLex ((1 : ℤ), (0 : ℤ)) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
    show HahnSeries.addVal (ℤ ×ₗ ℤ) k a = _
    rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]
  have hvc : v c = ((toLex ((0 : ℤ), (1 : ℤ)) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
    show HahnSeries.addVal (ℤ ×ₗ ℤ) k c = _
    rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]
  have ha : a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hc : 0 < v c := by
    rw [hvc, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by simp⟩)
  have hac : ∀ n : ℕ, n • v c < v a := by
    intro n
    rw [hvc, hva, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, lex_nsmul_toLex]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl one_pos)
  have hfst : ∀ x : HahnSeries (ℤ ×ₗ ℤ) k, x ≠ 0 → (∀ m : ℕ, m • v c ≤ v x) →
      1 ≤ (ofLex x.order).1 := by
    intro x hx hxd
    refine one_le_fst_of_forall_nsmul_le fun m => ?_
    have := hxd m
    rw [hvc, ← WithTop.coe_nsmul] at this
    have hv : v x = (x.order : WithTop (ℤ ×ₗ ℤ)) := HahnSeries.addVal_apply_of_ne hx
    rw [hv, WithTop.coe_le_coe] at this
    exact this
  have hprod : ∀ x y : HahnSeries (ℤ ×ₗ ℤ) k, (∀ m : ℕ, m • v c ≤ v x) →
      (∀ m : ℕ, m • v c ≤ v y) → v a < v (x * y) := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul, v.map_zero, hva]
      exact WithTop.coe_lt_top _
    by_cases hy0 : y = 0
    · rw [hy0, mul_zero, v.map_zero, hva]
      exact WithTop.coe_lt_top _
    have h1 := hfst x hx0 hx
    have h2 := hfst y hy0 hy
    have hxv : v x = (x.order : WithTop (ℤ ×ₗ ℤ)) := HahnSeries.addVal_apply_of_ne hx0
    have hyv : v y = (y.order : WithTop (ℤ ×ₗ ℤ)) := HahnSeries.addVal_apply_of_ne hy0
    rw [v.map_mul, hxv, hyv, hva, ← WithTop.coe_add, WithTop.coe_lt_coe, Prod.Lex.lt_iff]
    left
    simp only [ofLex_toLex, ofLex_add, Prod.fst_add]
    omega
  obtain ⟨hW, hS⟩ := not_weakDimensionLETwo_and_not_isSylvesterDomain v ha hc hac hprod
  exact ⟨hW, fun h => not_isRightCoherent_series v ha hc hac Unit
    ((IsRightCoherent.ringEquiv_iff Series.toPowerSeries).mpr h), hS⟩

end Hahn

end B0176
