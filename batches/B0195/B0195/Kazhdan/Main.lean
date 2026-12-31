module

public import B0195.Kazhdan.Transfer
public import B0195.Kazhdan.Representation

public section

namespace B0195

open Finset Filter
open scoped Pointwise symmDiff

theorem kazhdan_uniform_expansion :
    ∀ (G : Type*) [Group G] (H : Subgroup G) (c : ℕ → Subgroup G) (K : Type) [Group K]
    (Q : Finset K) (ε : ℝ), GroupApproximation.IsKazhdanPair.{0, 0} K Q ε →
    ∀ ι : H →* K, ι.range.FiniteIndex → ∀ N : ℕ → Subgroup K, (∀ j, (N j).FiniteIndex) →
    (∀ᶠ j in atTop, (c j).subgroupOf H = (N j).comap ι) → UniformExpansion H c := by
  intro G _ H c K _ Q ε hQ ι hfin N hN hev
  classical
  have hε : 0 < ε := hQ.1
  let _ : Fintype (K ⧸ ι.range) := Fintype.ofFinite _
  refine ⟨transferSet ι ι.range Q, ε ^ 2 / (Q.card + 1), by positivity, hev.mono fun j hj A => ?_⟩
  have := hN j
  set M : Subgroup K := N j ⊓ ι.range with hMdef
  have hMP : M ≤ ι.range := inf_le_right
  have : Finite (K ⧸ M) := inferInstance
  let _ : Fintype (K ⧸ M) := Fintype.ofFinite _
  let π : K ⧸ M → K ⧸ ι.range := Subgroup.quotientMapOfLE hMP
  have hπ : ∀ (k : K) (x : K ⧸ M), π (k • x) = k • π x := by
    intro k x
    induction x using QuotientGroup.induction_on with
    | H a =>
      simp only [π, MulAction.Quotient.smul_mk, Subgroup.quotientMapOfLE_apply_mk]
  have hrel : ∀ h h' : H, (h⁻¹ * h' ∈ (c j).subgroupOf H ↔ (ι h)⁻¹ * ι h' ∈ M) := by
    intro h h'
    rw [hj, Subgroup.mem_comap, hMdef, Subgroup.mem_inf, map_mul, map_inv]
    constructor
    · intro h1
      exact ⟨h1, ⟨h⁻¹ * h', by rw [map_mul, map_inv]⟩⟩
    · exact fun h1 => h1.1
  let e : H ⧸ (c j).subgroupOf H → K ⧸ M := Quotient.map' ι fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact (hrel a b).1 hab
  have he : Function.Injective e := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with
    | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
    exact QuotientGroup.eq.2 ((hrel a b).2 (QuotientGroup.eq.1 hxy))
  have hrange : ∀ x, π x = ((1 : K) : K ⧸ ι.range) ↔ x ∈ Set.range e := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H k =>
    simp only [π, Subgroup.quotientMapOfLE_apply_mk]
    constructor
    · intro hk
      have hk' : k ∈ ι.range := by
        have := QuotientGroup.eq.1 hk.symm
        simpa using this
      obtain ⟨h, rfl⟩ := hk'
      exact ⟨(h : H ⧸ (c j).subgroupOf H), rfl⟩
    · rintro ⟨y, hy⟩
      induction y using QuotientGroup.induction_on with
      | H h =>
      have : ((ι h : K) : K ⧸ M) = (k : K ⧸ M) := hy
      rw [QuotientGroup.eq] at this
      have hk : k ∈ ι.range := by
        have h1 : (ι h)⁻¹ * k ∈ ι.range := hMP this
        have h2 : ι h ∈ ι.range := ⟨h, rfl⟩
        have := mul_mem h2 h1
        rwa [mul_inv_cancel_left] at this
      exact (QuotientGroup.eq.2 (by simpa using hk)).symm
  have heq : ∀ (h : H) (d : H ⧸ (c j).subgroupOf H), e (h • d) = ι h • e d := by
    intro h d
    induction d using QuotientGroup.induction_on with
    | H a =>
    show ((ι (h * a) : K) : K ⧸ M) = ι h • ((ι a : K) : K ⧸ M)
    rw [map_mul, MulAction.Quotient.smul_mk, smul_eq_mul]
  have : Finite (H ⧸ (c j).subgroupOf H) := Finite.of_injective e he
  have hexp : ∀ B : Set (K ⧸ M), ε ^ 2 * (B.ncard : ℝ) * (Bᶜ.ncard : ℝ) ≤
      (Nat.card (K ⧸ M) : ℝ) * ∑ q ∈ Q, (((q • B) ∆ B).ncard : ℝ) := by
    intro B
    rw [Nat.card_eq_fintype_card]
    exact kazhdan_expansion hQ B
  have ht := transfer_expansion (D := H ⧸ (c j).subgroupOf H) (X := K ⧸ M) ι.range ι rfl π hπ e
    he hrange heq Q hexp A
  have hQ1 : (Q.card : ℝ) ≤ Q.card + 1 := by linarith
  have hS : 0 ≤ (Nat.card (H ⧸ (c j).subgroupOf H) : ℝ) *
      ∑ s ∈ transferSet ι ι.range Q, (((s • A) ∆ A).ncard : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hpos : (0 : ℝ) < Q.card + 1 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

end B0195
