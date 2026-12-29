module

public import B0176.Coherence.RingEquiv
public import B0176.Series.SingleLetter
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u v w

theorem nsmul_le_nsmul_of_le {M : Type*} [AddMonoid M] [Preorder M] [AddLeftMono M] {x : M}
    (hx : 0 ≤ x) {i j : ℕ} (h : i ≤ j) : i • x ≤ j • x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_nsmul]
  exact le_add_of_nonneg_right (nsmul_nonneg hx k)

section Field

variable {K : Type u} [Field K]

theorem sum_eq_of_weighted_sum_eq {a c hn : K} (ha : a ≠ 0) (hc0 : c ≠ 0) (n : ℕ) (t : ℕ → K)
    (h2 : ∑ i ∈ range (n + 1), a * (c ^ (i * i))⁻¹ * t i = a * hn) :
    ∑ i ∈ range n, c ^ (n * n - i * i) * t i + t n = c ^ (n * n) * hn := by
  have hcn : c ^ (n * n) ≠ 0 := pow_ne_zero _ hc0
  have h3 : a * (c ^ (n * n))⁻¹ * ∑ i ∈ range (n + 1), c ^ (n * n - i * i) * t i =
      a * (c ^ (n * n))⁻¹ * (c ^ (n * n) * hn) := by
    rw [Finset.mul_sum]
    have e1 : a * (c ^ (n * n))⁻¹ * (c ^ (n * n) * hn) = a * hn := by
      rw [show a * (c ^ (n * n))⁻¹ * (c ^ (n * n) * hn) =
        a * hn * ((c ^ (n * n))⁻¹ * c ^ (n * n)) by ring, inv_mul_cancel₀ hcn, mul_one]
    rw [e1, ← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by have := mem_range.mp hi; omega
    rw [pow_sub₀ c hc0 (Nat.mul_le_mul hi' hi'),
      show a * (c ^ (n * n))⁻¹ * (c ^ (n * n) * (c ^ (i * i))⁻¹ * t i) =
        a * (c ^ (i * i))⁻¹ * t i * ((c ^ (n * n))⁻¹ * c ^ (n * n)) by ring,
      inv_mul_cancel₀ hcn, mul_one]
  have h4 := mul_left_cancel₀ (mul_ne_zero ha (inv_ne_zero hcn)) h3
  rwa [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h4

end Field

section Valued

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem nsmul_ne_top {α : WithTop Γ} (hα : α ≠ ⊤) (n : ℕ) : n • α ≠ ⊤ := by
  obtain ⟨δ, rfl⟩ := WithTop.ne_top_iff_exists.mp hα
  rw [← WithTop.coe_nsmul]
  exact WithTop.coe_ne_top

theorem nonneg_of_le_mul {x y : K} (hy : v y ≠ ⊤) (h : v y ≤ v (x * y)) : 0 ≤ v x := by
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hy
  rw [v.map_mul, ← hβ] at h
  cases hx : v x with
  | top => exact le_top
  | coe γ =>
    rw [hx, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    have h' : (0 : Γ) ≤ γ := by simpa using add_le_add_right h (-β)
    exact_mod_cast h'

theorem le_val_of_sum_eq {c g₀ h : K} (hc : 0 ≤ v c) (m : ℕ) (t : ℕ → K)
    (ht : ∀ i, 0 ≤ v (t i)) (hh : 0 ≤ v h)
    (heq : ∑ i ∈ range (m + 1), c ^ ((m + 1) * (m + 1) - i * i) * t i + g₀ =
      c ^ ((m + 1) * (m + 1)) * h) :
    m • v c ≤ v g₀ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : (2 * m + 1) • v c ≤
      v (∑ i ∈ range (m + 1), c ^ ((m + 1) * (m + 1) - i * i) * t i) := by
    refine v.map_le_sum fun i hi => ?_
    have hi' : i ≤ m := by have := mem_range.mp hi; omega
    have hii : i * i ≤ m * m := Nat.mul_le_mul hi' hi'
    have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    have hk : 2 * m + 1 ≤ (m + 1) * (m + 1) - i * i := by omega
    rw [v.map_mul, v.map_pow]
    exact le_add_of_le_of_nonneg (nsmul_le_nsmul_of_le hc hk) (ht i)
  have hm2 : m ≤ 2 * m + 1 := by omega
  have hlt' : v g₀ < v (∑ i ∈ range (m + 1), c ^ ((m + 1) * (m + 1) - i * i) * t i) :=
    lt_of_lt_of_le hlt (le_trans (nsmul_le_nsmul_of_le hc hm2) hsum)
  have h1 := v.map_add_eq_of_lt_right hlt'
  rw [heq, v.map_mul, v.map_pow] at h1
  have hm : m ≤ (m + 1) * (m + 1) := le_trans (Nat.le_succ m) (Nat.le_mul_self (m + 1))
  have h2 : m • v c ≤ ((m + 1) * (m + 1)) • v c + v h :=
    le_add_of_le_of_nonneg (nsmul_le_nsmul_of_le hc hm) hh
  rw [h1] at h2
  exact absurd hlt (not_lt.mpr h2)

theorem le_val_of_mul_eq {X : Type w} (x : X) {a c : K} (ha : a ≠ 0) (haV : a ∈ integer v)
    (hc : 0 ≤ v c) (hc0 : c ≠ 0) (e : ℕ → integer v)
    (he : ∀ k, (e k : K) = a * (c ^ (k * k))⁻¹) (g h : Series (integer v) X)
    (hgh : Series.ofPowerSeries x (PowerSeries.mk e) * g = Series.C ⟨a, haV⟩ * h) (m : ℕ) :
    m • v c ≤ v (g.coeff [] : K) := by
  have h1 : (Series.ofPowerSeries x (PowerSeries.mk e) * g).coeff (List.replicate (m + 1) x) =
      (Series.C (⟨a, haV⟩ : integer v) * h).coeff (List.replicate (m + 1) x) := by rw [hgh]
  rw [Series.coeff_mul_replicate, Series.coeff_C_mul] at h1
  have h1' := congrArg (integer v).subtype h1
  simp only [map_sum, map_mul, Subring.coe_subtype, Series.coeff_ofPowerSeries_replicate,
    PowerSeries.coeff_mk, he] at h1'
  have h2 := sum_eq_of_weighted_sum_eq ha hc0 (m + 1)
    (fun i => ((g.coeff (List.replicate (m + 1 - i) x) : integer v) : K)) h1'
  have key := le_val_of_sum_eq v (h := ((h.coeff (List.replicate (m + 1) x) : integer v) : K))
    hc m (fun i => ((g.coeff (List.replicate (m + 1 - i) x) : integer v) : K))
    (fun i => (g.coeff (List.replicate (m + 1 - i) x)).2)
    (h.coeff (List.replicate (m + 1) x)).2 h2
  simpa using key

theorem not_spansKernel {X : Type w} (x : X) {a c : K} (ha : a ≠ 0) (haV : a ∈ integer v)
    (hc : 0 < v c) (hcTop : v c ≠ ⊤) (hc0 : c ≠ 0) (hac : ∀ m : ℕ, m • v c ≤ v a)
    (e : ℕ → integer v) (he : ∀ k, (e k : K) = a * (c ^ (k * k))⁻¹)
    (hint : ∀ b : K, (∀ m : ℕ, m • v c ≤ v b) → ∀ k : ℕ, b * (c ^ (k * k))⁻¹ ∈ integer v)
    {l : ℕ} (U : Mat (Series (integer v) X) 2 l) :
    ¬ SpansKernel !![Series.ofPowerSeries x (PowerSeries.mk e), -Series.C ⟨a, haV⟩] U := by
  rintro ⟨hAU, hspan⟩
  set E := Series.ofPowerSeries x (PowerSeries.mk e) with hE
  set aV : integer v := ⟨a, haV⟩ with haVdef
  have hrow : ∀ (y : Mat (Series (integer v) X) 2 1) (k : Fin 1),
      (!![E, -Series.C aV] * y) 0 k = E * y 0 k - Series.C aV * y 1 k := by
    intro y k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    show E * y 0 k + -Series.C aV * y 1 k = E * y 0 k - Series.C aV * y 1 k
    rw [neg_mul, sub_eq_add_neg]
  have hbnd : ∀ k : Fin l, ∀ m : ℕ,
      m • v c ≤ v ((Series.constantCoeff (U 0 k) : integer v) : K) := by
    intro k m
    have h0 : (!![E, -Series.C aV] * U) 0 k = 0 := by rw [hAU, Matrix.zero_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
    have h0' : E * U 0 k = Series.C aV * U 1 k := by
      rw [← sub_eq_zero, sub_eq_add_neg, ← neg_mul]
      exact h0
    exact le_val_of_mul_eq v x ha haV hc.le hc0 e he (U 0 k) (U 1 k) h0' m
  have hspan' : ∀ b : integer v, (∀ m : ℕ, m • v c ≤ v (b : K)) →
      ∃ r : Fin l → integer v, b = ∑ k, Series.constantCoeff (U 0 k) * r k := by
    intro b hb
    let φ : ℕ → integer v := fun k => ⟨(b : K) * (c ^ (k * k))⁻¹, hint b hb k⟩
    have hEH : E * Series.C b = Series.C aV * Series.ofPowerSeries x (PowerSeries.mk φ) := by
      refine Series.ext fun w => ?_
      rw [Series.coeff_mul_C, Series.coeff_C_mul, hE]
      by_cases hw : w = List.replicate w.length x
      · rw [hw, Series.coeff_ofPowerSeries_replicate, Series.coeff_ofPowerSeries_replicate,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        apply Subtype.ext
        show (e w.length : K) * (b : K) = a * ((b : K) * (c ^ (w.length * w.length))⁻¹)
        rw [he]
        ring
      · have hz : ∀ p : PowerSeries (integer v), (Series.ofPowerSeries x p).coeff w = 0 := by
          intro p
          simp [Series.ofPowerSeries, hw]
        rw [hz, hz, zero_mul, mul_zero]
    let y : Mat (Series (integer v) X) 2 1 :=
      !![Series.C b; Series.ofPowerSeries x (PowerSeries.mk φ)]
    have hy : !![E, -Series.C aV] * y = 0 := by
      refine Matrix.ext fun i k => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      have hk : k = 0 := Subsingleton.elim _ _
      subst hi hk
      rw [hrow]
      show E * Series.C b - Series.C aV * Series.ofPowerSeries x (PowerSeries.mk φ) = 0
      rw [hEH, sub_self]
    obtain ⟨d, hd⟩ := hspan y hy
    have h00 : Series.C b = ∑ k, U 0 k * d k 0 := by
      have := congrFun (congrFun hd 0) 0
      rw [Matrix.mul_apply] at this
      exact this
    have h00' := congrArg Series.constantCoeff h00
    rw [Series.constantCoeff_C, map_sum] at h00'
    simp only [map_mul] at h00'
    exact ⟨fun k => Series.constantCoeff (d k 0), h00'⟩
  have hval : ∀ b : integer v, (∀ m : ℕ, m • v c ≤ v (b : K)) →
      ∃ r : Fin l → integer v,
        (b : K) = ∑ k, ((Series.constantCoeff (U 0 k) : integer v) : K) * (r k : K) := by
    intro b hb
    obtain ⟨r, hr⟩ := hspan' b hb
    refine ⟨r, ?_⟩
    have hcoe := map_sum (integer v).subtype (fun k => Series.constantCoeff (U 0 k) * r k) univ
    simp only [map_mul] at hcoe
    rw [hr]
    exact hcoe
  obtain ⟨r, hr⟩ := hval aV hac
  have hsum0 : ∑ k, ((Series.constantCoeff (U 0 k) : integer v) : K) * (r k : K) ≠ 0 := by
    rw [← hr]
    exact ha
  obtain ⟨k₁, -, -⟩ := exists_ne_zero_of_sum_ne_zero hsum0
  obtain ⟨k₀, -, hk₀⟩ := exists_min_image (univ : Finset (Fin l))
    (fun k => v ((Series.constantCoeff (U 0 k) : integer v) : K)) ⟨k₁, mem_univ _⟩
  set u₀ : K := ((Series.constantCoeff (U 0 k₀) : integer v) : K) with hu₀
  have hmin : ∀ b : integer v, (∀ m : ℕ, m • v c ≤ v (b : K)) → v u₀ ≤ v (b : K) := by
    intro b hb
    obtain ⟨r', hr'⟩ := hval b hb
    rw [hr']
    refine v.map_le_sum fun k _ => ?_
    rw [v.map_mul]
    exact le_add_of_le_of_nonneg (hk₀ k (mem_univ _)) (r' k).2
  have hu₀top : v u₀ ≠ ⊤ := ne_top_of_le_ne_top ((v.ne_top_iff).mpr ha) (hmin aV hac)
  have hsplit : v u₀ = v (u₀ * c⁻¹) + v c := by
    rw [← v.map_mul, inv_mul_cancel_right₀ hc0]
  have hbnd' : ∀ m : ℕ, m • v c ≤ v (u₀ * c⁻¹) := by
    intro m
    have h1 : (m + 1) • v c ≤ v u₀ := hbnd k₀ (m + 1)
    rw [hsplit, succ_nsmul] at h1
    exact (WithTop.add_le_add_iff_right hcTop).mp h1
  have hbV : u₀ * c⁻¹ ∈ integer v := by
    show 0 ≤ v (u₀ * c⁻¹)
    simpa using hbnd' 0
  have h2 : v u₀ ≤ v (u₀ * c⁻¹) := hmin ⟨u₀ * c⁻¹, hbV⟩ hbnd'
  have hbtop : v (u₀ * c⁻¹) ≠ ⊤ := by
    intro h
    rw [h, WithTop.top_add] at hsplit
    exact hu₀top hsplit
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hbtop
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp hcTop
  rw [hsplit, ← hβ, ← hδ, ← WithTop.coe_add, WithTop.coe_le_coe] at h2
  have hδpos : (0 : Γ) < δ := by
    rw [← hδ] at hc
    exact_mod_cast hc
  have hδle : δ ≤ 0 := by simpa using add_le_add_left h2 (-β)
  exact absurd hδpos (not_lt.mpr hδle)

theorem not_isRightCoherent_series {a c : K} (ha : a ≠ 0) (hc : 0 < v c)
    (hac : ∀ n : ℕ, n • v c < v a) (X : Type w) [Nonempty X] :
    ¬ IsRightCoherent (Series (integer v) X) := by
  intro hcoh
  obtain ⟨x⟩ := ‹Nonempty X›
  have hca : v c < v a := by simpa using hac 1
  have hcTop : v c ≠ ⊤ := ne_top_of_lt hca
  have hc0 : c ≠ 0 := (v.ne_top_iff).mp hcTop
  have hac' : ∀ m : ℕ, m • v c ≤ v a := fun m => (hac m).le
  have haV : a ∈ integer v := by
    show 0 ≤ v a
    simpa using hac' 0
  have hint : ∀ b : K, (∀ m : ℕ, m • v c ≤ v b) → ∀ k : ℕ,
      b * (c ^ (k * k))⁻¹ ∈ integer v := by
    intro b hb k
    show 0 ≤ v (b * (c ^ (k * k))⁻¹)
    refine nonneg_of_le_mul v (y := c ^ (k * k)) ?_ ?_
    · rw [v.map_pow]
      exact nsmul_ne_top hcTop _
    · rw [inv_mul_cancel_right₀ (pow_ne_zero _ hc0), v.map_pow]
      exact hb _
  let e : ℕ → integer v := fun k => ⟨a * (c ^ (k * k))⁻¹, hint a hac' k⟩
  obtain ⟨l, U, hU⟩ := hcoh !![Series.ofPowerSeries x (PowerSeries.mk e), -Series.C ⟨a, haV⟩]
  exact not_spansKernel v x ha haV hc hcTop hc0 hac' e (fun _ => rfl) hint U hU

end Valued

theorem higherRankIncoherence : Statements.HigherRankIncoherence := by
  intro K _ Γ _ _ _ v a c ha hc hac
  refine ⟨fun h => ?_, fun X _ => ⟨not_isRightCoherent_series v ha hc hac X, fun h => ?_⟩⟩
  · exact not_isRightCoherent_series v ha hc hac Unit
      ((IsRightCoherent.ringEquiv_iff Series.toPowerSeries).mpr h)
  · exact not_isRightCoherent_series v ha hc hac X
      ((IsRightCoherent.ringEquiv_iff Series.reverse).mpr h)

end B0176
