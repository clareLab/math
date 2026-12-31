module

public import B0195.Expansion.Basic
public import B0135.Coinduction.Orbits

public section

namespace B0195

open Finset B0135 MulAction
open scoped Pointwise symmDiff

theorem ncard_symmDiff_inv_smul {Γ D : Type*} [Group Γ] [MulAction Γ D] (A : Set D) (s : Γ) :
    ((s⁻¹ • A) ∆ A).ncard = ((s • A) ∆ A).ncard := by
  rw [← Set.ncard_smul_set s, Set.smul_set_symmDiff, smul_inv_smul, symmDiff_comm]

theorem ncard_fiber_sum {D L : Type*} [Fintype D] [DecidableEq L] (b : D → L) :
    ∑ a ∈ univ.image b, ((b ⁻¹' {a}).ncard : ℝ) = Nat.card D := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset D)) (t := univ.image b)
    (f := b) (fun x _ => mem_image_of_mem b (mem_univ x))
  rw [card_univ, ← Nat.card_eq_fintype_card] at h
  rw [h, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp

theorem ncard_ne_comp_smul {Γ D L : Type*} [Group Γ] [MulAction Γ D] [Fintype D] [DecidableEq L]
    (b : D → L) (s : Γ) :
    ({x | b (s • x) ≠ b x}.ncard : ℝ) =
      ∑ a ∈ univ.image b, (((s • b ⁻¹' {a}) ∆ (b ⁻¹' {a})).ncard : ℝ) / 2 := by
  classical
  have hset : {x | b (s • x) ≠ b x} = (univ.filter fun x => b (s • x) ≠ b x : Finset D) := by
    ext x
    simp
  have h := Finset.card_eq_sum_card_fiberwise (s := univ.filter fun x => b (s • x) ≠ b x)
    (t := univ.image b) (f := b) (fun x _ => mem_image_of_mem b (mem_univ x))
  rw [hset, Set.ncard_coe_finset, h, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ncard_symmDiff_inv_smul, ncard_symmDiff_smul_eq_two_mul]
  have hA : ((univ.filter fun x => b (s • x) ≠ b x).filter fun x => b x = a) =
      (b ⁻¹' {a} \ s⁻¹ • b ⁻¹' {a}).toFinset := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_sdiff,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨h1, rfl⟩
  rw [hA, ← Set.ncard_eq_toFinset_card']
  push_cast
  ring

theorem exists_value_near {Γ D L : Type*} [Group Γ] [MulAction Γ D] [Finite D] [Nonempty L]
    (S : Finset Γ) {κ : ℝ} (hκ : 0 < κ)
    (hexp : ∀ A : Set D, κ * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) ≤
      (Nat.card D : ℝ) * ∑ s ∈ S, (((s • A) ∆ A).ncard : ℝ)) (b : D → L) :
    ∃ a : L, κ * ({x | b x ≠ a}.ncard : ℝ) ≤
      2 * ∑ s ∈ S, ({x | b (s • x) ≠ b x}.ncard : ℝ) := by
  classical
  cases nonempty_fintype D
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨a⟩ := ‹Nonempty L›
    refine ⟨a, ?_⟩
    simp only [Set.eq_empty_of_isEmpty, Set.ncard_empty, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, le_refl]
  set T := univ.image b
  have hT : T.Nonempty := univ_nonempty.image b
  obtain ⟨a₀, -, hmax⟩ := T.exists_max_image (fun a => (b ⁻¹' {a}).ncard) hT
  refine ⟨a₀, ?_⟩
  set n := Nat.card D
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.card_pos
  have hfib := ncard_fiber_sum b
  have hcomp : ∀ a : L, ((b ⁻¹' {a})ᶜ.ncard : ℝ) = n - (b ⁻¹' {a}).ncard := by
    intro a
    have := Set.ncard_add_ncard_compl (b ⁻¹' {a})
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast this
  have hne : ({x | b x ≠ a₀}.ncard : ℝ) = n - (b ⁻¹' {a₀}).ncard := by
    rw [← hcomp]
    rfl
  have hsum : 2 * ∑ s ∈ S, ({x | b (s • x) ≠ b x}.ncard : ℝ) =
      ∑ a ∈ T, ∑ s ∈ S, (((s • b ⁻¹' {a}) ∆ (b ⁻¹' {a})).ncard : ℝ) := by
    simp_rw [ncard_ne_comp_smul b]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hlow : κ * n * (n - (b ⁻¹' {a₀}).ncard) ≤
      n * ∑ a ∈ T, ∑ s ∈ S, (((s • b ⁻¹' {a}) ∆ (b ⁻¹' {a})).ncard : ℝ) := by
    calc κ * n * (n - (b ⁻¹' {a₀}).ncard)
        = ∑ a ∈ T, κ * ((b ⁻¹' {a}).ncard : ℝ) * (n - (b ⁻¹' {a₀}).ncard) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hfib]
      _ ≤ ∑ a ∈ T, κ * ((b ⁻¹' {a}).ncard : ℝ) * ((b ⁻¹' {a})ᶜ.ncard : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [hcomp a]
          have : ((b ⁻¹' {a}).ncard : ℝ) ≤ (b ⁻¹' {a₀}).ncard := by exact_mod_cast hmax a ha
          have h0 : (0 : ℝ) ≤ κ * ((b ⁻¹' {a}).ncard : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) h0
      _ ≤ ∑ a ∈ T, (n : ℝ) * ∑ s ∈ S, (((s • b ⁻¹' {a}) ∆ (b ⁻¹' {a})).ncard : ℝ) :=
          Finset.sum_le_sum fun a _ => hexp _
      _ = _ := by rw [Finset.mul_sum]
  rw [hne, ← hsum] at *
  rw [← hsum] at hlow
  have : κ * (n - (b ⁻¹' {a₀}).ncard) * n ≤
      (2 * ∑ s ∈ S, ({x | b (s • x) ≠ b x}.ncard : ℝ)) * n := by linarith
  exact le_of_mul_le_mul_right this hn

theorem exists_equivariant_near {G : Type*} [Group G] (H : Subgroup G) (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] {L : Type*} [MulAction H L] [Nonempty L]
    (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (S : Finset H) {κ : ℝ} (hκ : 0 < κ)
    (hexp : ∀ A : Set (H ⧸ N.subgroupOf H), κ * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) ≤
      (Nat.card (H ⧸ N.subgroupOf H) : ℝ) * ∑ s ∈ S, (((s • A) ∆ A).ncard : ℝ))
    (φ : G ⧸ N → L) :
    ∃ ψ : G ⧸ N → L, (∀ (h : H) (v : G ⧸ N), ψ (h • v) = h • ψ v) ∧
      κ * ({v | φ v ≠ ψ v}.ncard : ℝ) ≤
        2 * ∑ s ∈ S, ({v | φ (s • v) ≠ s • φ v}.ncard : ℝ) := by
  classical
  have := finite_quotient_subgroupOf H N
  have := finite_orbits H N
  cases nonempty_fintype (orbitRel.Quotient H (G ⧸ N))
  have hout : ∀ (h : H) (x : H ⧸ N.subgroupOf H), ∃ n ∈ N.subgroupOf H,
      (h • x).out = h * x.out * n := by
    intro h x
    refine ⟨(h * x.out)⁻¹ * (h • x).out, ?_, by group⟩
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rfl
  let b : orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H → L :=
    fun o x => x.out⁻¹ • φ (orbitPoint H N o x)
  have hb : ∀ o x (s : H), b o (s • x) ≠ b o x ↔
      φ (s • orbitPoint H N o x) ≠ s • φ (orbitPoint H N o x) := by
    intro o x s
    obtain ⟨n, hn, hx⟩ := hout s x
    simp only [b, hx, orbitPoint_smul, mul_inv_rev, mul_smul, hL _ (inv_mem hn), ne_eq]
    rw [not_iff_not, smul_left_cancel_iff, inv_smul_eq_iff]
  choose a ha using fun o => exists_value_near S hκ hexp (b o)
  let ψ : G ⧸ N → L := fun v =>
    ((orbitEquiv H N).symm v).2.out • a ((orbitEquiv H N).symm v).1
  have hψ : ∀ o x, ψ (orbitPoint H N o x) = x.out • a o := by
    intro o x
    have : (orbitEquiv H N).symm (orbitPoint H N o x) = (o, x) :=
      (orbitEquiv H N).symm_apply_eq.2 rfl
    simp only [ψ, this]
  refine ⟨ψ, ?_, ?_⟩
  · intro h v
    obtain ⟨⟨o, x⟩, rfl⟩ := (orbitEquiv H N).surjective v
    rw [orbitEquiv_apply, ← orbitPoint_smul, hψ, hψ]
    obtain ⟨n, hn, hx⟩ := hout h x
    rw [hx, mul_smul, mul_smul, hL n hn]
  · have hcount : ∀ P : G ⧸ N → Prop, ({v | P v}.ncard : ℝ) =
        ∑ o, ({x | P (orbitPoint H N o x)}.ncard : ℝ) := by
      intro P
      have e : {v | P v}.ncard =
          {p : orbitRel.Quotient H (G ⧸ N) × (H ⧸ N.subgroupOf H) |
            p.2 ∈ {x | P (orbitPoint H N p.1 x)}}.ncard := by
        rw [← Set.ncard_image_of_injective _ (orbitEquiv H N).injective]
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hv
          refine ⟨(orbitEquiv H N).symm v, ?_, by simp⟩
          show P (orbitEquiv H N ((orbitEquiv H N).symm v))
          rw [Equiv.apply_symm_apply]
          exact hv
        · rintro ⟨p, hp, rfl⟩
          exact hp
      rw [e.trans (ncard_setOf_prod (fun o => {x | P (orbitPoint H N o x)})), Nat.cast_sum]
    rw [hcount, Finset.mul_sum]
    simp_rw [hcount, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun o _ => ?_
    have h1 : {x | φ (orbitPoint H N o x) ≠ ψ (orbitPoint H N o x)} = {x | b o x ≠ a o} := by
      ext x
      simp only [Set.mem_ofPred_eq, hψ, b, ne_eq, inv_smul_eq_iff]
    have h2 : ∀ s : H, {x | φ (s • orbitPoint H N o x) ≠ s • φ (orbitPoint H N o x)} =
        {x | b o (s • x) ≠ b o x} := by
      intro s
      ext x
      exact (hb o x s).symm
    rw [h1]
    simp_rw [h2]
    rw [← Finset.mul_sum]
    exact ha o

end B0195
