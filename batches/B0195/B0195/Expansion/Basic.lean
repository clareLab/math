module

public import B0195.Statements.Main
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Analysis.Complex.Basic

public section

namespace B0195

open Filter Finset
open scoped Pointwise symmDiff

def UniformSpectralGap {G : Type*} [Group G] (H : Subgroup G) (c : ℕ → Subgroup G) : Prop :=
  ∃ (S : Finset H) (η : ℝ), (∀ s ∈ S, s⁻¹ ∈ S) ∧ 0 < η ∧ ∀ᶠ j in atTop,
    ∀ f : H ⧸ (c j).subgroupOf H → ℂ,
      η * ∑ᶠ x, ‖f x - (∑ᶠ y, f y) / (Nat.card (H ⧸ (c j).subgroupOf H) : ℂ)‖ ^ 2 ≤
        ∑ s ∈ S, ∑ᶠ x, ‖f (s⁻¹ • x) - f x‖ ^ 2

def UniformCayleyCheeger {G : Type*} [Group G] (H : Subgroup G) (c : ℕ → Subgroup G) : Prop :=
  ∃ (S : Finset H) (h₀ : ℝ), (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set H) = ⊤ ∧ 0 < h₀ ∧
    ∀ᶠ j in atTop, ∀ A : Set (H ⧸ (c j).subgroupOf H), A.Nonempty →
      2 * A.ncard ≤ Nat.card (H ⧸ (c j).subgroupOf H) →
      h₀ * (A.ncard : ℝ) ≤ ({e : (H ⧸ (c j).subgroupOf H) × S | e.1 ∈ A ∧
        (QuotientGroup.mk (e.1.out * (e.2 : H)) : H ⧸ (c j).subgroupOf H) ∉ A}.ncard : ℝ)

theorem ncard_mul_ncard_compl_eq_zero {X : Type*} [Infinite X] (A : Set X) :
    A.ncard * Aᶜ.ncard = 0 := by
  rcases A.finite_or_infinite with hA | hA
  · have hc : Aᶜ.Infinite := fun h => Set.infinite_univ (by simpa using hA.union h)
    simp [hc.ncard]
  · simp [hA.ncard]

theorem sum_ite_mem {X R : Type*} [Fintype X] [NonAssocSemiring R] (A : Set X)
    [DecidablePred (· ∈ A)] (a b : R) :
    ∑ x, (if x ∈ A then a else b) = (A.ncard : R) * a + (Aᶜ.ncard : R) * b := by
  have h1 : (univ.filter fun x => x ∈ A) = A.toFinset := by ext; simp
  have h2 : (univ.filter fun x => ¬ x ∈ A) = Aᶜ.toFinset := by ext; simp
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h1, h2,
    ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']

theorem finsum_norm_indicator_smul_sub {Γ X : Type*} [Group Γ] [MulAction Γ X] [Finite X]
    (A : Set X) (s : Γ) :
    ∑ᶠ x, ‖A.indicator (fun _ => (1 : ℂ)) (s⁻¹ • x) - A.indicator (fun _ => (1 : ℂ)) x‖ ^ 2 =
      (((s • A) ∆ A).ncard : ℝ) := by
  classical
  cases nonempty_fintype X
  rw [finsum_eq_sum_of_fintype]
  have hpt : ∀ x, ‖A.indicator (fun _ => (1 : ℂ)) (s⁻¹ • x) - A.indicator (fun _ => (1 : ℂ)) x‖ ^ 2
      = if x ∈ (s • A) ∆ A then (1 : ℝ) else 0 := by
    intro x
    by_cases h1 : s⁻¹ • x ∈ A <;> by_cases h2 : x ∈ A <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, Set.mem_symmDiff,
        Set.mem_smul_set_iff_inv_smul_mem]
  simp_rw [hpt]
  rw [sum_ite_mem]
  simp

theorem finsum_norm_indicator_sub_mean {X : Type*} [Finite X] (A : Set X) :
    ∑ᶠ x, ‖A.indicator (fun _ => (1 : ℂ)) x -
      (∑ᶠ y, A.indicator (fun _ => (1 : ℂ)) y) / (Nat.card X : ℂ)‖ ^ 2 =
      (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) / Nat.card X := by
  classical
  cases nonempty_fintype X
  have hsum : ∑ᶠ y, A.indicator (fun _ => (1 : ℂ)) y = (A.ncard : ℂ) := by
    rw [finsum_eq_sum_of_fintype]
    have : ∀ y, A.indicator (fun _ => (1 : ℂ)) y = if y ∈ A then (1 : ℂ) else 0 := by
      intro y
      by_cases h : y ∈ A <;> simp [h]
    simp_rw [this]
    rw [sum_ite_mem]
    simp
  have hn := Set.ncard_add_ncard_compl A
  set p := A.ncard
  set q := Aᶜ.ncard
  rw [hsum, finsum_eq_sum_of_fintype]
  have hpt : ∀ x, ‖A.indicator (fun _ => (1 : ℂ)) x - (p : ℂ) / (Nat.card X : ℂ)‖ ^ 2 =
      if x ∈ A then (1 - (p : ℝ) / Nat.card X) ^ 2 else ((p : ℝ) / Nat.card X) ^ 2 := by
    intro x
    by_cases h : x ∈ A
    · have e : (1 : ℂ) - (p : ℂ) / (Nat.card X : ℂ) = ((1 - (p : ℝ) / Nat.card X : ℝ) : ℂ) := by
        push_cast; ring
      simp only [Set.indicator_of_mem h, h, ↓reduceIte]
      rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · have e : (0 : ℂ) - (p : ℂ) / (Nat.card X : ℂ) = ((-((p : ℝ) / Nat.card X) : ℝ) : ℂ) := by
        push_cast; ring
      simp only [Set.indicator_of_notMem h, h, ↓reduceIte]
      rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
  simp_rw [hpt]
  rw [sum_ite_mem]
  rw [← hn]
  rcases Nat.eq_zero_or_pos (p + q) with h0 | h0
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    simp only [hp, hq, show A.ncard = 0 from hp, show Aᶜ.ncard = 0 from hq, Nat.cast_zero, zero_mul,
      mul_zero, add_zero, zero_div]
  · have h0' : ((p + q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
    push_cast
    ring

theorem expansion_of_spectral_gap {Γ X : Type*} [Group Γ] [MulAction Γ X] [Finite X]
    (S : Finset Γ) (η : ℝ)
    (h : ∀ f : X → ℂ, η * ∑ᶠ x, ‖f x - (∑ᶠ y, f y) / (Nat.card X : ℂ)‖ ^ 2 ≤
        ∑ s ∈ S, ∑ᶠ x, ‖f (s⁻¹ • x) - f x‖ ^ 2) (A : Set X) :
    η * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) ≤
      (Nat.card X : ℝ) * ∑ s ∈ S, (((s • A) ∆ A).ncard : ℝ) := by
  have h1 := h (A.indicator fun _ => (1 : ℂ))
  rw [finsum_norm_indicator_sub_mean] at h1
  simp_rw [finsum_norm_indicator_smul_sub] at h1
  rcases Nat.eq_zero_or_pos (Nat.card X) with h0 | h0
  · have := Set.ncard_add_ncard_compl A
    have hp : A.ncard = 0 := by omega
    simp [hp, h0]
  · have h0' : (0 : ℝ) < Nat.card X := by exact_mod_cast h0
    have e : η * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) =
        (Nat.card X : ℝ) * (η * ((A.ncard : ℝ) * (Aᶜ.ncard : ℝ) / Nat.card X)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 h0'.le

theorem ncard_symmDiff_smul_eq_two_mul {Q Γ : Type*} [Group Γ] [MulAction Γ Q] [Finite Q]
    (B : Set Q) (t : Γ) :
    ((t • B) ∆ B).ncard = 2 * (B \ t • B).ncard := by
  have hd : Disjoint (t • B \ B) (B \ t • B) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx.2 hx'.1
  rw [Set.symmDiff_def, Set.ncard_union_eq hd]
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (t • B) B
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard B (t • B)
  rw [Set.ncard_smul_set, Set.inter_comm] at h1
  omega

theorem ncard_edge_boundary_inv {Q ι : Type*} [Group Q] [Finite Q] [Fintype ι] (t : ι → Q)
    (B : Set Q) :
    ({e : Q × ι | e.1 ∈ B⁻¹ ∧ e.1 * t e.2 ∉ B⁻¹}.ncard : ℝ) =
      ∑ i, ((B \ t i • B).ncard : ℝ) := by
  classical
  cases nonempty_fintype Q
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones, Nat.cast_sum, Set.toFinset_ofPred,
    Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hset : {x : Q | x ∈ B⁻¹ ∧ x * t i ∉ B⁻¹} = (B \ t i • B)⁻¹ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inv, Set.mem_sdiff, Set.mem_smul_set_iff_inv_smul_mem,
      smul_eq_mul, mul_inv_rev]
  rw [← Set.ncard_inv (B \ t i • B), ← hset, Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones,
    Nat.cast_sum, Set.toFinset_ofPred, Finset.sum_filter]

theorem expansion_of_cheeger {Q ι : Type*} [Group Q] [Finite Q] [Fintype ι] (t : ι → Q)
    {h₀ : ℝ}
    (h : ∀ A : Set Q, A.Nonempty → 2 * A.ncard ≤ Nat.card Q →
      h₀ * (A.ncard : ℝ) ≤ ({e : Q × ι | e.1 ∈ A ∧ e.1 * t e.2 ∉ A}.ncard : ℝ))
    (B : Set Q) :
    2 * h₀ * (B.ncard : ℝ) * (Bᶜ.ncard : ℝ) ≤
      (Nat.card Q : ℝ) * ∑ i, (((t i • B) ∆ B).ncard : ℝ) := by
  have hsum : ∀ C : Set Q, (∑ i, (((t i • C) ∆ C).ncard : ℝ)) =
      2 * ({e : Q × ι | e.1 ∈ C⁻¹ ∧ e.1 * t e.2 ∉ C⁻¹}.ncard : ℝ) := by
    intro C
    rw [ncard_edge_boundary_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ncard_symmDiff_smul_eq_two_mul]
    push_cast
    ring
  have hn := Set.ncard_add_ncard_compl B
  have key : ∀ C : Set Q, C.Nonempty → 2 * C.ncard ≤ Nat.card Q →
      2 * h₀ * (C.ncard : ℝ) ≤ ∑ i, (((t i • C) ∆ C).ncard : ℝ) := by
    intro C hC hC2
    rw [hsum]
    have := h C⁻¹ hC.inv (by rwa [Set.ncard_inv])
    rw [Set.ncard_inv] at this
    linarith
  have hS : 0 ≤ ∑ i, (((t i • B) ∆ B).ncard : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  rcases B.eq_empty_or_nonempty with hB | hB
  · simp [hB]
  by_cases h2 : 2 * B.ncard ≤ Nat.card Q
  · have := key B hB h2
    have hc : (Bᶜ.ncard : ℝ) ≤ Nat.card Q := by exact_mod_cast (by omega : Bᶜ.ncard ≤ Nat.card Q)
    calc 2 * h₀ * (B.ncard : ℝ) * (Bᶜ.ncard : ℝ) ≤ (∑ i, (((t i • B) ∆ B).ncard : ℝ)) * Bᶜ.ncard :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (∑ i, (((t i • B) ∆ B).ncard : ℝ)) * Nat.card Q := mul_le_mul_of_nonneg_left hc hS
      _ = _ := mul_comm _ _
  · rcases Bᶜ.eq_empty_or_nonempty with hBc | hBc
    · rw [hBc, Set.ncard_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hS
    have h2' : 2 * Bᶜ.ncard ≤ Nat.card Q := by omega
    have := key Bᶜ hBc h2'
    have he : ∀ i, (t i • Bᶜ) ∆ Bᶜ = (t i • B) ∆ B := fun i => by
      rw [Set.smul_set_compl, compl_symmDiff_compl]
    simp_rw [he] at this
    have hc : (B.ncard : ℝ) ≤ Nat.card Q := by exact_mod_cast (by omega : B.ncard ≤ Nat.card Q)
    calc 2 * h₀ * (B.ncard : ℝ) * (Bᶜ.ncard : ℝ) = 2 * h₀ * (Bᶜ.ncard : ℝ) * B.ncard := by ring
      _ ≤ (∑ i, (((t i • B) ∆ B).ncard : ℝ)) * B.ncard :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (∑ i, (((t i • B) ∆ B).ncard : ℝ)) * Nat.card Q := mul_le_mul_of_nonneg_left hc hS
      _ = _ := mul_comm _ _

theorem uniformExpansion_of_uniformSpectralGap {G : Type*} [Group G] {H : Subgroup G}
    {c : ℕ → Subgroup G} (h : UniformSpectralGap H c) : UniformExpansion H c := by
  obtain ⟨S, η, -, hη, hev⟩ := h
  refine ⟨S, η, hη, hev.mono fun j hj A => ?_⟩
  rcases finite_or_infinite (H ⧸ (c j).subgroupOf H) with hX | hX
  · exact expansion_of_spectral_gap S η hj A
  · rw [mul_assoc, ← Nat.cast_mul, ncard_mul_ncard_compl_eq_zero, Nat.card_eq_zero_of_infinite]
    simp

theorem quotient_smul_eq_mul {H : Type*} [Group H] (N : Subgroup H) [N.Normal] (s : H)
    (x : H ⧸ N) : s • x = (s : H ⧸ N) * x := by
  induction x using QuotientGroup.induction_on with
  | H y => rfl

theorem uniformExpansion_of_uniformCayleyCheeger {G : Type*} [Group G] {H : Subgroup G}
    {c : ℕ → Subgroup G} (hc : ∀ j, (c j).Normal) (h : UniformCayleyCheeger H c) :
    UniformExpansion H c := by
  obtain ⟨S, h₀, -, -, hh₀, hev⟩ := h
  refine ⟨S, 2 * h₀, by positivity, hev.mono fun j hj B => ?_⟩
  have : ((c j).subgroupOf H).Normal := (hc j).subgroupOf H
  rcases finite_or_infinite (H ⧸ (c j).subgroupOf H) with hX | hX
  · have hsmul : ∀ s : H, s • B = (s : H ⧸ (c j).subgroupOf H) • B := by
      intro s
      ext x
      simp only [Set.mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, (quotient_smul_eq_mul _ s y).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, quotient_smul_eq_mul _ s y⟩
    have hedge : ∀ A : Set (H ⧸ (c j).subgroupOf H),
        {e : (H ⧸ (c j).subgroupOf H) × S | e.1 ∈ A ∧
          (QuotientGroup.mk (e.1.out * (e.2 : H)) : H ⧸ (c j).subgroupOf H) ∉ A} =
        {e : (H ⧸ (c j).subgroupOf H) × S | e.1 ∈ A ∧
          e.1 * ((e.2 : H) : H ⧸ (c j).subgroupOf H) ∉ A} := by
      intro A
      ext e
      simp only [Set.mem_ofPred_eq, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    have := expansion_of_cheeger (Q := H ⧸ (c j).subgroupOf H) (ι := S)
      (fun s => ((s : H) : H ⧸ (c j).subgroupOf H))
      (fun A hA hA2 => by rw [← hedge]; exact hj A hA hA2) B
    simp_rw [← hsmul] at this
    rw [← Finset.sum_coe_sort S]
    exact this
  · rw [mul_assoc, ← Nat.cast_mul, ncard_mul_ncard_compl_eq_zero, Nat.card_eq_zero_of_infinite]
    simp

theorem spectral_cheeger_expansion :
    ∀ (G : Type*) [Group G] (H : Subgroup G) (c : ℕ → Subgroup G), (∀ j, (c j).Normal) →
    (UniformSpectralGap H c → UniformExpansion H c) ∧
    (UniformCayleyCheeger H c → UniformExpansion H c) := by
  intro G _ H c hc
  exact ⟨uniformExpansion_of_uniformSpectralGap, uniformExpansion_of_uniformCayleyCheeger hc⟩

end B0195
