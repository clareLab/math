module

public import B0182.Correspondence.QuotientOrder
public import B0182.Correspondence.EmpiricalPeriod

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric

theorem dvd_of_primary_infinite {Γ : Type*} [AddCommGroup Γ] {p m : ℕ} (hp : p.Prime)
    (ht : ∀ x : Γ, m • x = 0) (h : (Statements.primary Γ p).Infinite) : p ∣ m := by
  by_contra hn
  refine h ((Set.finite_singleton 0).subset ?_)
  rintro x ⟨r, hr⟩
  have hc : Nat.Coprime (p ^ r) m := ((hp.coprime_iff_not_dvd).2 hn).pow_left r
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hr)
    (addOrderOf_dvd_of_nsmul_eq_zero (ht x))
  rw [hc, Nat.dvd_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.1 hd

variable {m k : ℕ} [NeZero m] {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]
  (hbound : ∀ p : ℕ, p.Prime → p ∣ m →
    BddAbove (Set.range fun i => Nat.card ((p • ·) '' Statements.primary (G i) p)) ∧
    (p + 2 < k → BddAbove (Set.range fun i => Nat.card (Statements.primary (G i) p))))
  (i : ℕ → ι) (L : ∀ j, (ℕ →₀ ZMod m) →+ G (i j))

include hbound in
omit [NeZero m] in
theorem primary_limitKernel (F : Ultrafilter ℕ) :
    let Q := (ℕ →₀ ZMod m) ⧸ limitKernel L F
    ∀ p : ℕ, p.Prime → (Statements.primary Q p).Infinite →
      ((p • ·) '' Statements.primary Q p).Finite ∧ k ≤ p + 2 := by
  intro Q p hp hinf
  have ht : ∀ x : ℕ →₀ ZMod m, m • x = 0 := by
    intro x
    ext j
    simp
  have hd := dvd_of_primary_infinite hp (limitKernel_quotient_torsion L F ht) hinf
  obtain ⟨⟨C, hC⟩, hD⟩ := hbound p hp hd
  refine ⟨finite_image_primary_limitKernel L F (C := C) fun j =>
    hC (Set.mem_range_self (i j)), ?_⟩
  by_contra! hlt
  obtain ⟨D, hD⟩ := hD hlt
  have h : ((1 • ·) '' Statements.primary Q p).Finite :=
    finite_image_primary_limitKernel L F (C := D) fun j => by
      simpa using (show Nat.card (Statements.primary (G (i j)) p) ≤ D from
        hD (Set.mem_range_self (i j)))
  exact hinf (by simpa using h)

include hbound in
theorem isAbramov_of_limitKernel (ha : Statements.AbramovBoundedExponent) (hk : 2 ≤ k)
    (F : Ultrafilter ℕ) {X : Type} [MeasurableSpace X] [AddAction (ℕ →₀ ZMod m) X]
    (μ : Measure X) (hs : Statements.IsSystem (ℕ →₀ ZMod m) μ)
    (he : Statements.IsErgodicAction (ℕ →₀ ZMod m) μ)
    (ho : Statements.IsOfOrderAtMost (ℕ →₀ ZMod m) μ k)
    (hK : ∀ γ ∈ limitKernel L F, ∀ᵐ x ∂μ, γ +ᵥ x = x) :
    Statements.IsAbramov (ℕ →₀ ZMod m) μ k := by
  let K := limitKernel L F
  let Q := (ℕ →₀ ZMod m) ⧸ K
  let : AddAction Q X := quotientAddAction K
  have ht : ∀ x : ℕ →₀ ZMod m, m • x = 0 := by
    intro x
    ext j
    simp
  have hx : ∃ t : ℕ, 0 < t ∧ ∀ x : Q, t • x = 0 :=
    ⟨m, Nat.pos_of_ne_zero (NeZero.ne m), limitKernel_quotient_torsion L F ht⟩
  have hs' := isSystem_quotientAddAction K hK hs
  have := hs.measurableConstVAdd
  have := hs.vaddInvariantMeasure
  have := hs.isProbabilityMeasure
  have := hs'.measurableConstVAdd
  have := hs'.vaddInvariantMeasure
  let : ∀ j, Fintype (supportedBelow m j) := fun j =>
    @Fintype.ofFinite _ (finite_supportedBelow m j)
  have hm : Monotone (supportedBelow m) := fun _ _ hle => supportedBelow_mono hle
  refine isAbramov_of_quotientAddAction K hK
    ((ha Q hx k hk).2 (primary_limitKernel G hbound i L F) X μ hs'
      (isErgodicAction_quotientAddAction K hK he) ?_)
  exact isOfOrderAtMost_of_surjective (QuotientAddGroup.mk' K) (ae_quotientVAdd_mk K hK)
    (QuotientAddGroup.mk'_surjective K) _ hm exists_mem_supportedBelow ho

end B0182
