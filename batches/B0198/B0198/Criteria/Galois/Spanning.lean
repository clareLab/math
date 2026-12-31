module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Module.NatInt

@[expose] public section

noncomputable section

namespace B0198.Criteria

section Spanning

variable {T : Type*} [AddCommGroup T] {k : ℕ}

theorem pow_smul_apply_eq (hD1 : ∀ x : T, 2 ^ k • x = 0 → ∃ y, x = 2 • y)
    (hD3 : ∀ x : T, 2 ^ (k + 1) • x = 0) {x₀ x₁ x : T} {α β : ℕ}
    (hx : 2 ^ k • x = α • (2 ^ k • x₀) + β • (2 ^ k • x₁)) (g : AddMonoid.End T) :
    2 ^ k • g x = α • (2 ^ k • g x₀) + β • (2 ^ k • g x₁) := by
  obtain ⟨y, hy⟩ := hD1 (x - α • x₀ - β • x₁) (by
    rw [smul_sub, smul_sub, hx, smul_comm (2 ^ k) α x₀, smul_comm (2 ^ k) β x₁]
    abel)
  have hx' : x = α • x₀ + β • x₁ + 2 • y := by rw [← hy]; abel
  have h0 : 2 ^ k • 2 • g y = 0 := by
    rw [smul_smul, ← pow_succ, ← map_nsmul, hD3, map_zero]
  rw [hx', map_add, map_add, map_nsmul, map_nsmul, map_nsmul, smul_add, smul_add, h0, add_zero,
    smul_comm (2 ^ k) α, smul_comm (2 ^ k) β]

theorem pow_smul_mul_self_lower (hD1 : ∀ x : T, 2 ^ k • x = 0 → ∃ y, x = 2 • y)
    (hD3 : ∀ x : T, 2 ^ (k + 1) • x = 0) {x₀ x₁ : T}
    (hD4 : ∀ x : T, ∃ α β : ℕ, 2 ^ k • x = α • (2 ^ k • x₀) + β • (2 ^ k • x₁))
    {B : AddMonoid.End T} (hB₀ : 2 ^ k • B x₀ = 2 ^ k • x₁) (hB₁ : 2 ^ k • B x₁ = 0)
    (x : T) : 2 ^ k • (B * B) x = 0 := by
  obtain ⟨α, β, hx⟩ := hD4 x
  have h1 := pow_smul_apply_eq hD1 hD3 hx B
  rw [hB₀, hB₁, smul_zero, add_zero] at h1
  have h2 : 2 ^ k • B x = 0 • (2 ^ k • x₀) + α • (2 ^ k • x₁) := by rw [h1, zero_smul, zero_add]
  change 2 ^ k • B (B x) = 0
  rw [pow_smul_apply_eq hD1 hD3 h2 B, hB₁]
  simp

theorem pow_smul_mul_self_upper (hD1 : ∀ x : T, 2 ^ k • x = 0 → ∃ y, x = 2 • y)
    (hD3 : ∀ x : T, 2 ^ (k + 1) • x = 0) {x₀ x₁ : T}
    (hD4 : ∀ x : T, ∃ α β : ℕ, 2 ^ k • x = α • (2 ^ k • x₀) + β • (2 ^ k • x₁))
    {C : AddMonoid.End T} (hC₀ : 2 ^ k • C x₀ = 0) (hC₁ : 2 ^ k • C x₁ = 2 ^ k • x₀)
    (x : T) : 2 ^ k • (C * C) x = 0 := by
  obtain ⟨α, β, hx⟩ := hD4 x
  have h1 := pow_smul_apply_eq hD1 hD3 hx C
  rw [hC₀, hC₁, smul_zero, zero_add] at h1
  have h2 : 2 ^ k • C x = β • (2 ^ k • x₀) + 0 • (2 ^ k • x₁) := by rw [h1, zero_smul, add_zero]
  change 2 ^ k • C (C x) = 0
  rw [pow_smul_apply_eq hD1 hD3 h2 C, hC₀]
  simp

def scaledPreimage (c : ℕ) (S : AddSubgroup (AddMonoid.End T)) :
    AddSubgroup (AddMonoid.End T) where
  carrier := {f | c • f ∈ S}
  add_mem' {f g} hf hg := by
    change c • (f + g) ∈ S
    rw [smul_add]
    exact S.add_mem hf hg
  zero_mem' := by simp
  neg_mem' {f} hf := by
    change c • -f ∈ S
    rw [smul_neg]
    exact S.neg_mem hf

theorem pow_smul_mem_closure {G : Type*} [Monoid G] (act : G →* AddMonoid.End T)
    (hD1 : ∀ x : T, 2 ^ k • x = 0 → ∃ y, x = 2 • y)
    (hD2 : ∀ f : AddMonoid.End T, (∀ x, 2 ^ k • f x = 0) → ∃ g, f = 2 • g)
    (hD3 : ∀ x : T, 2 ^ (k + 1) • x = 0) {x₀ x₁ : T}
    (hD4 : ∀ x : T, ∃ α β : ℕ, 2 ^ k • x = α • (2 ^ k • x₀) + β • (2 ^ k • x₁))
    {σ τ : G} {B C : AddMonoid.End T} {v w : ℕ}
    (hB : act σ - 1 = 2 ^ (v + 1) • B) (hC : act τ - 1 = 2 ^ (w + 1) • C)
    (hB₀ : 2 ^ k • B x₀ = 2 ^ k • x₁) (hB₁ : 2 ^ k • B x₁ = 0)
    (hC₀ : 2 ^ k • C x₀ = 0) (hC₁ : 2 ^ k • C x₁ = 2 ^ k • x₀) (f : AddMonoid.End T) :
    2 ^ (v + w + 2) • f ∈ AddSubgroup.closure (Set.range act) := by
  set S := AddSubgroup.closure (Set.range act)
  set Z := scaledPreimage (2 ^ (v + w + 2)) S
  have hact : ∀ g, act g ∈ S := fun g => AddSubgroup.subset_closure ⟨g, rfl⟩
  have hone : (1 : AddMonoid.End T) ∈ S := by rw [← map_one act]; exact hact 1
  have hpow : (2 : ℕ) ^ (v + w + 2) = 2 ^ (w + 1) * 2 ^ (v + 1) := by
    rw [← pow_add]; ring_nf
  have hpow' : (2 : ℕ) ^ (v + w + 2) = 2 ^ (v + 1) * 2 ^ (w + 1) := by
    rw [← pow_add]; ring_nf
  have hZB : B ∈ Z := by
    change 2 ^ (v + w + 2) • B ∈ S
    rw [hpow, mul_smul, ← hB]
    exact AddSubgroup.nsmul_mem _ (S.sub_mem (hact σ) hone) _
  have hZC : C ∈ Z := by
    change 2 ^ (v + w + 2) • C ∈ S
    rw [hpow', mul_smul, ← hC]
    exact AddSubgroup.nsmul_mem _ (S.sub_mem (hact τ) hone) _
  have hprod : ∀ (g h : G) (P Q : AddMonoid.End T), act g - 1 = P → act h - 1 = Q →
      P * Q ∈ S := by
    intro g h P Q hP hQ
    rw [← hP, ← hQ]
    have e : (act g - 1) * (act h - 1) = act (g * h) - act g - act h + 1 := by
      rw [map_mul]; noncomm_ring
    rw [e]
    exact S.add_mem (S.sub_mem (S.sub_mem (hact _) (hact _)) (hact _)) hone
  have hZBC : B * C ∈ Z := by
    change 2 ^ (v + w + 2) • (B * C) ∈ S
    rw [hpow', ← smul_mul_smul_comm]
    exact hprod σ τ _ _ hB hC
  have hZCB : C * B ∈ Z := by
    change 2 ^ (v + w + 2) • (C * B) ∈ S
    rw [hpow, ← smul_mul_smul_comm]
    exact hprod τ σ _ _ hC hB
  have hr : ∀ (g h : AddMonoid.End T) (x : T) (α β : ℕ),
      2 ^ k • h x = α • (2 ^ k • x₀) + β • (2 ^ k • x₁) →
      2 ^ k • (g * h) x = α • (2 ^ k • g x₀) + β • (2 ^ k • g x₁) :=
    fun g h x α β hx => pow_smul_apply_eq hD1 hD3 hx g
  have hCB₀ : 2 ^ k • (C * B) x₀ = 2 ^ k • x₀ := by
    rw [hr C B x₀ 0 1 (by rw [hB₀]; simp), hC₁]; simp
  have hCB₁ : 2 ^ k • (C * B) x₁ = 0 := by
    rw [hr C B x₁ 0 0 (by rw [hB₁]; simp)]; simp
  have hBC₀ : 2 ^ k • (B * C) x₀ = 0 := by
    rw [hr B C x₀ 0 0 (by rw [hC₀]; simp)]; simp
  have hBC₁ : 2 ^ k • (B * C) x₁ = 2 ^ k • x₁ := by
    rw [hr B C x₁ 1 0 (by rw [hC₁]; simp), hB₀]; simp
  have hstep : ∀ f : AddMonoid.End T, ∃ g, f - 2 • g ∈ Z := by
    intro f
    obtain ⟨α, β, h0⟩ := hD4 (f x₀)
    obtain ⟨γ, δ, h1⟩ := hD4 (f x₁)
    set c := α • (C * B) + β • B + γ • C + δ • (B * C)
    have hc : c ∈ Z := Z.add_mem (Z.add_mem (Z.add_mem (Z.nsmul_mem hZCB α)
      (Z.nsmul_mem hZB β)) (Z.nsmul_mem hZC γ)) (Z.nsmul_mem hZBC δ)
    have hval : ∀ x, (f - c) x = f x - (α • (C * B) x + β • B x + γ • C x + δ • (B * C) x) := by
      intro x
      rfl
    have e0 : 2 ^ k • (f - c) x₀ = 0 := by
      rw [hval, smul_sub, smul_add, smul_add, smul_add, smul_comm _ α, smul_comm _ β,
        smul_comm _ γ, smul_comm _ δ, hCB₀, hB₀, hC₀, hBC₀, h0]
      simp
    have e1 : 2 ^ k • (f - c) x₁ = 0 := by
      rw [hval, smul_sub, smul_add, smul_add, smul_add, smul_comm _ α, smul_comm _ β,
        smul_comm _ γ, smul_comm _ δ, hCB₁, hB₁, hC₁, hBC₁, h1]
      simp
    obtain ⟨g, hg⟩ := hD2 (f - c) fun x => by
      obtain ⟨α', β', hx⟩ := hD4 x
      rw [pow_smul_apply_eq hD1 hD3 hx (f - c), e0, e1]
      simp
    refine ⟨g, ?_⟩
    rw [← hg, sub_sub_cancel]
    exact hc
  have hiter : ∀ (j : ℕ) (f : AddMonoid.End T), ∃ g, f - 2 ^ j • g ∈ Z := by
    intro j
    induction j with
    | zero => exact fun f => ⟨f, by simp⟩
    | succ j ih =>
      intro f
      obtain ⟨g, hg⟩ := ih f
      obtain ⟨g', hg'⟩ := hstep g
      refine ⟨g', ?_⟩
      have e : f - 2 ^ (j + 1) • g' = (f - 2 ^ j • g) + 2 ^ j • (g - 2 • g') := by
        rw [smul_sub, smul_smul, ← pow_succ]
        abel
      rw [e]
      exact Z.add_mem hg (Z.nsmul_mem hg' _)
  obtain ⟨g, hg⟩ := hiter (k + 1) f
  have h0 : 2 ^ (k + 1) • g = 0 := by
    ext x
    exact hD3 (g x)
  rw [h0, sub_zero] at hg
  exact hg

end Spanning

end B0198.Criteria
