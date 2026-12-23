module

public import B0079.Circulation.Grouped
public import B0073.GirthBound

@[expose] public section

universe u

namespace B0079

open B0073 Finset Matrix Module
open scoped ENNReal

def FlowBound (N : Network) (ρ : ℝ) : Prop :=
  ∀ (X Y : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [AddCommGroup Y]
    [Module ℂ Y] [FiniteDimensional ℂ Y] (b : ℕ) (M : N.E ⊕ N.S → X →ₗ[ℂ] Y),
    IsCirculation N.augmentedEnds M → (∀ a, finrank ℂ (LinearMap.range (M a)) ≤ b) →
      (ncRank (fun i : N.S => M (.inr i)) : ℝ) ≤ ρ * b * Fintype.card N.S

theorem flowBound_one (N : Network) : FlowBound N 1 := by
  intro X Y _ _ _ _ _ _ b M _ hb
  have h := ncRank_le_sum_finrank_range (fun i : N.S => M (.inr i))
  have h2 : ∑ i : N.S, finrank ℂ (LinearMap.range (M (.inr i))) ≤ ∑ _i : N.S, b :=
    Finset.sum_le_sum fun i _ => hb _
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  rw [one_mul, mul_comm]
  exact_mod_cast h.trans h2

theorem FlowBound.mono {N : Network} {ρ ρ' : ℝ} (h : FlowBound N ρ) (hρ : ρ ≤ ρ') :
    FlowBound N ρ' := by
  intro X Y _ _ _ _ _ _ b M hM hb
  refine (h X Y b M hM hb).trans ?_
  have : (0 : ℝ) ≤ b * Fintype.card N.S := by positivity
  nlinarith

theorem sum_flowFamily_inr (N : Network) {J : Type*} [Fintype J] [DecidableEq J]
    (owner : J → N.S) {T : ℕ} (edge : Fin T → N.E) (σ : Fin T → ℂ) (Y X : Matrix (Fin T) J ℂ) :
    ∑ s, N.flowFamily owner edge σ Y X (.inr s) = 1 := by
  simp only [Network.flowFamily]
  rw [← Matrix.diagonal_one]
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem code_le_of_flowBound (N : Network) (hcap : ∀ e, N.cap e = 1) {ρ : ℝ} (hρ1 : ρ < 1)
    (hS : 0 < Fintype.card N.S) (hfb : FlowBound N ρ) (K : Type u) [Field K] [CharZero K]
    {k n : ℕ} (hk : N.AchievesRate K k n) : (k : ℝ) ≤ ρ * n := by
  obtain ⟨C, hC, hload⟩ := hk
  obtain ⟨Y, hY⟩ := hC.exists_circulation
  obtain ⟨Y', X', hc⟩ := N.exists_complex_circulation Prod.fst _ _ Y _ hY
  obtain ⟨M, hMd⟩ : ∃ M, M = N.flowFamily Prod.fst (fun i => C[i].edge)
    (Network.orientationSign ℂ fun i => C[i].forward) Y' X' := ⟨_, rfl⟩
  rw [← hMd] at hc
  obtain ⟨b, hbd⟩ : ∃ b, b = max n k := ⟨_, rfl⟩
  have hlin : IsCirculation N.augmentedEnds (fun a => Matrix.toLin' (M a)) :=
    hc.map (Matrix.toLin' : Matrix (N.S × Fin k) (N.S × Fin k) ℂ ≃ₗ[ℂ] _).toAddMonoidHom
  have hb : ∀ a, finrank ℂ (LinearMap.range (Matrix.toLin' (M a))) ≤ b := by
    intro a
    have hr : finrank ℂ (LinearMap.range (Matrix.toLin' (M a))) = (M a).rank := rfl
    rw [hr, hbd, hMd]
    cases a with
    | inl e =>
      refine (N.rank_flowFamily_inl Prod.fst _ _ _ _ e).trans ?_
      rw [← Network.load_eq_card]
      have := hload e
      rw [hcap e, one_mul] at this
      exact this.trans (le_max_left _ _)
    | inr s =>
      rw [N.rank_flowFamily_inr]
      have : (univ.filter fun j : N.S × Fin k => j.1 = s).card = k := by
        rw [show (univ.filter fun j : N.S × Fin k => j.1 = s) = {s} ×ˢ univ by
          ext ⟨s', a⟩; simp [eq_comm]]
        simp
      rw [this]
      exact le_max_right _ _
  have hν : ncRank (fun i : N.S => Matrix.toLin' (M (.inr i))) = Fintype.card N.S * k := by
    rw [ncRank_eq_finrank_of_sum]
    · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    · rw [← map_sum, hMd, sum_flowFamily_inr, Matrix.toLin'_one]
  have h := hfb _ _ b _ hlin hb
  rw [hν] at h
  have hS' : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have h2 : (k : ℝ) ≤ ρ * b := by
    have : (Fintype.card N.S : ℝ) * k ≤ (ρ * b) * Fintype.card N.S := by exact_mod_cast h
    nlinarith
  rcases le_total k n with hkn | hkn
  · rw [hbd, max_eq_left hkn] at h2
    exact h2
  · rw [hbd, max_eq_right hkn] at h2
    have hk0 : (k : ℝ) ≤ 0 := by nlinarith
    have hk0' : k = 0 := by exact_mod_cast le_antisymm (by exact_mod_cast hk0) (Nat.zero_le k)
    have hn0 : n = 0 := Nat.le_zero.1 (hk0' ▸ hkn)
    simp [hk0', hn0]

theorem capacity_le_of_flowBound (N : Network) (hcap : ∀ e, N.cap e = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hS : 0 < Fintype.card N.S) (hfb : FlowBound N ρ) (K : Type u) [Field K]
    [CharZero K] : N.linearCodingCapacity K ≤ ENNReal.ofReal ρ := by
  unfold Network.linearCodingCapacity
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hk => ?_
  have h := code_le_of_flowBound N hcap hρ1 hS hfb K hk
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hρ0]
  exact ENNReal.ofReal_le_ofReal h

section RankLemmas

variable {K X Y X' Y' : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']
  [FiniteDimensional K Y] [FiniteDimensional K Y']

omit [FiniteDimensional K Y'] in
theorem finrank_range_comp_le (β : Y →ₗ[K] Y') (f : X →ₗ[K] Y) (α : X' →ₗ[K] X) :
    finrank K (LinearMap.range (β ∘ₗ f ∘ₗ α)) ≤ finrank K (LinearMap.range f) := by
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range α f))

theorem finrank_range_sub_le (f f' : X →ₗ[K] Y) :
    finrank K (LinearMap.range (f - f')) ≤
      finrank K (LinearMap.range f) + finrank K (LinearMap.range f') := by
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  exact Submodule.sub_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

theorem ncRank_le_of_forall_eq [FiniteDimensional K X] {ι : Type*} (M : ι → X →ₗ[K] Y)
    (T : X →ₗ[K] Y) (h : ∀ a, M a = T ∨ M a = -T) : ncRank M ≤ finrank K (LinearMap.range T) := by
  refine (ncRank_mono (M := fun _ : Unit => T)
    (fun U => imageSum_le_of_eq_neg (fun b => ⟨(), h b⟩) U)).trans ?_
  simpa using ncRank_le_sum_finrank_range (fun _ : Unit => T)

end RankLemmas

end B0079
