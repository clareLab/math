module

public import B0038.Linear.Rank
public import Mathlib.Data.Finset.Functor
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section

namespace B0038

open Module Polynomial

universe u

noncomputable section

variable {k : Type u} [Field k]

section Eigen

variable {E : Type*} [AddCommGroup E] [Module k E]

theorem aeval_apply_of_eigen (N : Module.End k E) (μ : k) (x : E) (hx : N x = μ • x)
    (p : k[X]) : aeval N p x = p.eval μ • x := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    simp
  · intro p q hp hq
    rw [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  · intro n a ih
    have e : (C a * X ^ (n + 1) : k[X]) = (C a * X ^ n) * X := by rw [pow_succ, mul_assoc]
    rw [e, map_mul, mul_apply_eq_comp, aeval_X, hx, map_smul, ih, smul_smul]
    congr 1
    simp only [eval_mul, eval_X, eval_C, eval_pow]
    ring

theorem exists_injective_add_smul [Infinite k] {Q : Type*} [FiniteDimensional k E]
    [AddCommGroup Q] [Module k Q] (Ψ₀ Ψ₁ : E →ₗ[k] Q) (h₀ : Function.Injective Ψ₀) :
    ∃ t : k, t ≠ 0 ∧ Function.Injective (Ψ₀ + t • Ψ₁) := by
  classical
  obtain ⟨L, hL⟩ := Ψ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h₀)
  set N : Module.End k E := L ∘ₗ Ψ₁ with hN
  have hmin : minpoly k N ≠ 0 := minpoly.ne_zero_of_finite k N
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (insert 0 ((minpoly k N).roots.toFinset.image fun μ => -μ⁻¹))
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  refine ⟨t, ht0, (injective_iff_map_eq_zero _).2 fun y hy => ?_⟩
  by_contra hy0
  have hLy : L (Ψ₀ y) = y := LinearMap.congr_fun hL y
  have h1 : y + t • N y = 0 := by
    have h := congrArg L hy
    rw [map_zero, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hLy] at h
    exact h
  have h2 : N y = (-t⁻¹) • y := by
    have h3 : t • N y = -y := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h1
    calc N y = t⁻¹ • (t • N y) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
      _ = (-t⁻¹) • y := by rw [h3, smul_neg, neg_smul]
  have h3 := aeval_apply_of_eigen N (-t⁻¹) y h2 (minpoly k N)
  rw [minpoly.aeval, LinearMap.zero_apply] at h3
  have h4 : (minpoly k N).eval (-t⁻¹) = 0 := by
    rcases smul_eq_zero.1 h3.symm with h | h
    · exact h
    · exact absurd h hy0
  apply ht
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨-t⁻¹, ?_, by simp⟩)
  rw [Multiset.mem_toFinset, mem_roots hmin]
  exact h4

end Eigen

section Seed

variable {U Q : Type*} [AddCommGroup U] [Module k U] [AddCommGroup Q] [Module k Q]

def seedMap {m : ℕ} (T : Fin m → U →ₗ[k] Q) (u : U) : (Fin m → k) →ₗ[k] Q :=
  ∑ j, (LinearMap.proj j : (Fin m → k) →ₗ[k] k).smulRight (T j u)

theorem seedMap_apply {m : ℕ} (T : Fin m → U →ₗ[k] Q) (u : U) (c : Fin m → k) :
    seedMap T u c = ∑ j, c j • T j u := by
  simp [seedMap]

theorem seedMap_add_smul {m : ℕ} (T : Fin m → U →ₗ[k] Q) (u v : U) (t : k) :
    seedMap T (u + t • v) = seedMap T u + t • seedMap T v := by
  refine LinearMap.ext fun c => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, seedMap_apply, seedMap_apply, seedMap_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, smul_add, smul_comm t (c j)]

theorem seedMap_zero {m : ℕ} (T : Fin m → U →ₗ[k] Q) : seedMap T 0 = 0 :=
  LinearMap.ext fun c => by simp [seedMap_apply]

theorem linearIndependent_of_seedMap_injective [FiniteDimensional k U] [FiniteDimensional k Q]
    {m : ℕ} (T : Fin m → U →ₗ[k] Q) (u : U)
    (h : Function.Injective (seedMap T u)) : LinearIndependent k fun j => T j u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : seedMap T u g = seedMap T u 0 := by rw [seedMap_apply, map_zero]; exact hg
  rw [h h1]
  rfl

theorem rank_jump [FiniteDimensional k Q] [Infinite k] {E : Type*}
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (A B : E →ₗ[k] Q) (c : E) (hc : A c = 0) (hB : B c ∉ LinearMap.range A) :
    ∃ t : k, rk A + 1 ≤ rk (A + t • B) := by
  classical
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  let Ψ₀ : (S × k) →ₗ[k] Q :=
    A ∘ₗ S.subtype ∘ₗ LinearMap.fst k S k + (LinearMap.snd k S k).smulRight (B c)
  let Ψ₁ : (S × k) →ₗ[k] Q := B ∘ₗ S.subtype ∘ₗ LinearMap.fst k S k
  have h₀ : Function.Injective Ψ₀ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨s, a⟩ := p
    have h : A s + a • B c = 0 := hp
    have ha : a = 0 := by
      by_contra ha
      apply hB
      refine ⟨-(a⁻¹ • (s : E)), ?_⟩
      have h2 : a • B c = -A s := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h
      calc A (-(a⁻¹ • (s : E))) = -(a⁻¹ • A s) := by rw [map_neg, map_smul]
        _ = a⁻¹ • (a • B c) := by rw [h2, smul_neg]
        _ = B c := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    subst ha
    rw [zero_smul, add_zero] at h
    have hs : s = 0 := by
      ext
      exact Submodule.disjoint_def.1 hS.disjoint _ (LinearMap.mem_ker.2 h) s.2
    rw [hs]
    rfl
  obtain ⟨t, ht0, ht⟩ := exists_injective_add_smul Ψ₀ Ψ₁ h₀
  refine ⟨t, ?_⟩
  have hrange : LinearMap.range (Ψ₀ + t • Ψ₁) ≤ LinearMap.range (A + t • B) := by
    rintro _ ⟨⟨s, a⟩, rfl⟩
    refine ⟨(s : E) + (t⁻¹ * a) • c, ?_⟩
    change (A + t • B) ((s : E) + (t⁻¹ * a) • c) = A s + a • B c + t • B s
    have key : t • (t⁻¹ * a) • B c = a • B c := by rw [smul_smul, mul_inv_cancel_left₀ ht0]
    rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul, map_smul, hc,
      smul_zero, add_zero, smul_add, key]
    abel
  have hdim : finrank k (S × k) = rk A + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
    have h1 := Submodule.finrank_add_eq_of_isCompl hS
    have h2 := rk_add_finrank_ker A
    omega
  calc rk A + 1 = finrank k (S × k) := hdim.symm
    _ = rk (Ψ₀ + t • Ψ₁) := (LinearMap.finrank_range_of_inj ht).symm
    _ ≤ rk (A + t • B) := Submodule.finrank_mono hrange

theorem exists_seed_core_infinite [FiniteDimensional k U] [FiniteDimensional k Q] [Infinite k]
    {m : ℕ} (T : Fin m → U →ₗ[k] Q)
    (hT : ∀ c : Fin m → k, c ≠ 0 → m ≤ rk (∑ j, c j • T j)) :
    ∃ u : U, LinearIndependent k fun j => T j u := by
  classical
  let P : ℕ → Prop := fun r => ∃ u : U, rk (seedMap T u) = r
  have hP0 : P 0 := ⟨0, by rw [seedMap_zero, rk_zero]⟩
  have hle : ∀ u : U, rk (seedMap T u) ≤ m := fun u =>
    (rk_le_finrank_dom _).trans (by rw [Module.finrank_fin_fun])
  obtain ⟨u₀, hu₀⟩ : P (Nat.findGreatest P m) := Nat.findGreatest_spec (Nat.zero_le m) hP0
  have hmax : ∀ u : U, rk (seedMap T u) ≤ rk (seedMap T u₀) := fun u => by
    rw [hu₀]
    exact Nat.le_findGreatest (hle u) ⟨u, rfl⟩
  by_cases hrm : rk (seedMap T u₀) = m
  · refine ⟨u₀, linearIndependent_of_seedMap_injective T u₀ ?_⟩
    rw [← LinearMap.ker_eq_bot]
    have h1 := rk_add_finrank_ker (seedMap T u₀)
    rw [hrm, Module.finrank_fin_fun] at h1
    exact Submodule.finrank_eq_zero.1 (by omega)
  · exfalso
    have hlt : rk (seedMap T u₀) < m := lt_of_le_of_ne (hle u₀) hrm
    have hker : LinearMap.ker (seedMap T u₀) ≠ ⊥ := by
      intro hb
      have h1 := rk_add_finrank_ker (seedMap T u₀)
      rw [hb, finrank_bot, Module.finrank_fin_fun] at h1
      omega
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    rw [LinearMap.mem_ker] at hc
    have hcmem : ∀ v : U, seedMap T v c ∈ LinearMap.range (seedMap T u₀) := by
      intro v
      by_contra hv
      obtain ⟨t, ht⟩ := rank_jump (seedMap T u₀) (seedMap T v) c hc hv
      rw [← seedMap_add_smul] at ht
      have := hmax (u₀ + t • v)
      omega
    have h3 : rk (∑ j, c j • T j) ≤ rk (seedMap T u₀) := by
      apply Submodule.finrank_mono
      rintro _ ⟨v, rfl⟩
      have e : (∑ j, c j • T j) v = seedMap T v c := by
        rw [seedMap_apply]
        simp
      rw [e]
      exact hcmem v
    have h4 := hT c hc0
    omega

theorem exists_seed_core_finite [FiniteDimensional k U] [FiniteDimensional k Q] [Finite k] {m : ℕ}
    (T : Fin m → U →ₗ[k] Q)
    (hT : ∀ c : Fin m → k, c ≠ 0 → m ≤ rk (∑ j, c j • T j)) :
    ∃ u : U, LinearIndependent k fun j => T j u := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨0, linearIndependent_empty_type⟩
  have : Fintype k := Fintype.ofFinite k
  have : Finite U := Module.finite_of_finite k
  have : Fintype U := Fintype.ofFinite U
  set q := Fintype.card k with hq
  set d := finrank k U with hd
  have hq0 : 0 < q := Fintype.card_pos
  have hmd : m ≤ d := by
    have hne : (fun _ => (1 : k)) ≠ (0 : Fin m → k) := by
      intro h
      have := congrFun h ⟨0, hm⟩
      simp at this
    exact (hT _ hne).trans (rk_le_finrank_dom _)
  have hcard : ∀ f : U →ₗ[k] Q,
      (Finset.univ.filter fun u => f u = 0).card = q ^ finrank k (LinearMap.ker f) := by
    intro f
    rw [← Module.card_eq_pow_finrank (K := k) (V := LinearMap.ker f),
      Fintype.card_of_subtype (Finset.univ.filter fun u => f u = 0) (fun x => by simp)]
  have hker : ∀ c : Fin m → k, c ≠ 0 →
      (Finset.univ.filter fun u => (∑ j, c j • T j) u = 0).card ≤ q ^ (d - m) := by
    intro c hc
    rw [hcard]
    apply Nat.pow_le_pow_right hq0
    have h1 := rk_add_finrank_ker (∑ j, c j • T j)
    have h2 := hT c hc
    omega
  let bad : Finset U := (Finset.univ.filter fun c : Fin m → k => c ≠ 0).biUnion
    fun c => Finset.univ.filter fun u => (∑ j, c j • T j) u = 0
  have hnz : (Finset.univ.filter fun c : Fin m → k => c ≠ 0).card = q ^ m - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hbad : bad.card < Fintype.card U := by
    calc bad.card ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin m → k => c ≠ 0),
          (Finset.univ.filter fun u => (∑ j, c j • T j) u = 0).card := Finset.card_biUnion_le
      _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin m → k => c ≠ 0), q ^ (d - m) :=
          Finset.sum_le_sum fun c hc => hker c (Finset.mem_filter.1 hc).2
      _ = (q ^ m - 1) * q ^ (d - m) := by rw [Finset.sum_const, smul_eq_mul, hnz]
      _ < q ^ d := by
          have h1 : 0 < q ^ (d - m) := pow_pos hq0 _
          have h2 : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq0
          have h3 : q ^ d = q ^ m * q ^ (d - m) := by rw [← pow_add, Nat.add_sub_cancel' hmd]
          rw [h3, Nat.sub_mul, one_mul]
          exact Nat.sub_lt (Nat.mul_pos (by omega) h1) h1
      _ = Fintype.card U := (Module.card_eq_pow_finrank (K := k) (V := U)).symm
  obtain ⟨u, hu⟩ : ∃ u, u ∉ bad := by
    by_contra h
    push Not at h
    have hsub : Finset.univ ⊆ bad := fun u _ => h u
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  refine ⟨u, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  have hg0 : g ≠ 0 := fun h => hgi (by rw [h]; rfl)
  apply hu
  rw [Finset.mem_biUnion]
  refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg0⟩, Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩⟩
  simpa using hg

theorem exists_seed_core [FiniteDimensional k U] [FiniteDimensional k Q] {m : ℕ}
    (T : Fin m → U →ₗ[k] Q)
    (hT : ∀ c : Fin m → k, c ≠ 0 → m ≤ rk (∑ j, c j • T j)) :
    ∃ u : U, LinearIndependent k fun j => T j u := by
  rcases finite_or_infinite k with hk | hk
  · exact exists_seed_core_finite T hT
  · exact exists_seed_core_infinite T hT

theorem exists_seed [FiniteDimensional k U] [FiniteDimensional k Q] {m : ℕ} (T : Fin m → U →ₗ[k] Q)
    (W : Submodule k Q)
    (hT : ∀ c : Fin m → k, c ≠ 0 → m + finrank k W ≤ rk (∑ j, c j • T j)) :
    ∃ u : U, LinearIndependent k fun j => W.mkQ (T j u) := by
  refine exists_seed_core (fun j => W.mkQ ∘ₗ T j) fun c hc => ?_
  have e : ∑ j, c j • (W.mkQ ∘ₗ T j) = W.mkQ ∘ₗ ∑ j, c j • T j :=
    LinearMap.ext fun u => by simp
  rw [e]
  have h1 := rk_le_rk_comp_add (∑ j, c j • T j) W.mkQ
  rw [Submodule.ker_mkQ] at h1
  have h2 := hT c hc
  have h3 := Submodule.finrank_quotient_add_finrank W
  omega

theorem rk_smul_eq [FiniteDimensional k U] [FiniteDimensional k Q] (c : k) (hc : c ≠ 0)
    (f : U →ₗ[k] Q) : rk (c • f) = rk f := by
  refine le_antisymm (rk_smul_le c f) ?_
  calc rk f = rk (c⁻¹ • (c • f)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ ≤ rk (c • f) := rk_smul_le _ _

end Seed

end

end B0038
