module

public import B0174.Linear.Subspace

@[expose] public section

namespace B0174

open Module B0038 Polynomial

noncomputable section

variable {k : Type*} [Field k]

theorem exists_half_subspace [IsAlgClosed k] {E V : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ι : V →ₗ[k] E) (π : E →ₗ[k] V) (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (α : Module.End k V) (β : Fin 5 → Module.End k V) (hβ : β 0 = 1)
    (T T' : Module.End k E) (hT : T ∘ₗ ι = ι ∘ₗ α) (C' : Fin 5 → Module.End k E)
    (hC' : ∀ i, T' * C' i = C' i * T') (mα r t : ℕ) (ht : t ≤ finrank k V)
    (hmα : ∀ μ : k, finrank k (LinearMap.ker (α - algebraMap k _ μ)) ≤ mα)
    (hrT : rk (T' - T) ≤ r) (hrC : ∀ i, rk (C' i - ι ∘ₗ β i ∘ₗ π) ≤ 4 * r) :
    ∃ W : Submodule k V, t ≤ 2 * finrank k W + 2 * mα + 26 * r ∧
      2 * finrank k W ≤ t + 8 * r ∧ ∀ i, defect (β i) W ≤ 48 * r := by
  obtain ⟨Ĉ, hĈ⟩ : ∃ Ĉ : Fin 5 → Module.End k E, Ĉ = fun i => ι ∘ₗ β i ∘ₗ π := ⟨_, rfl⟩
  have hrC' : ∀ i, rk (C' i - Ĉ i) ≤ 4 * r := fun i => by rw [hĈ]; exact hrC i
  have hĈ0 : rk (Ĉ 0) = finrank k V := by
    have h := rk_comp_comp_eq ι hinj π hsurj (β 0)
    simp only [hĈ]
    rw [h, hβ, Module.End.one_eq_id]
    unfold rk
    rw [LinearMap.range_id, finrank_top]
  have hĈle : ∀ i, LinearMap.range (Ĉ i) ≤ LinearMap.range ι := fun i => by
    rintro _ ⟨x, rfl⟩
    exact ⟨β i (π x), by simp [hĈ]⟩
  have hι : finrank k (LinearMap.range ι) = finrank k V := LinearMap.finrank_range_of_inj hinj
  obtain ⟨Z0, hZ0⟩ : ∃ Z0, Z0 = LinearMap.range (C' 0) := ⟨_, rfl⟩
  obtain ⟨Zs, hZs⟩ : ∃ Zs, Zs = Finset.univ.sup fun i => LinearMap.range (C' i) := ⟨_, rfl⟩
  have e0 : rk (C' 0) = finrank k Z0 := by rw [hZ0]; rfl
  have hZ0lo : finrank k V ≤ finrank k Z0 + 4 * r := by
    have h := rk_le_rk_add_rk_sub (Ĉ 0) (C' 0)
    rw [rk_sub_comm] at h
    have := hrC' 0
    omega
  have hZ0hi : finrank k Z0 ≤ finrank k V + 4 * r := by
    have h := rk_le_rk_add_rk_sub (C' 0) (Ĉ 0)
    have := hrC' 0
    omega
  have hZsle : finrank k Zs ≤ finrank k V + 20 * r := by
    have h := finrank_sup_range_le Finset.univ C' Ĉ
    rw [← hZs] at h
    have h2 : (Finset.univ.sup fun i => LinearMap.range (Ĉ i)) ≤ LinearMap.range ι :=
      Finset.sup_le fun i _ => hĈle i
    have h3 := Submodule.finrank_mono h2
    have h4 : ∑ i : Fin 5, rk (C' i - Ĉ i) ≤ ∑ _i : Fin 5, 4 * r :=
      Finset.sum_le_sum fun i _ => hrC' i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
    omega
  have hZ0Zs : Z0 ≤ Zs := by
    rw [hZ0, hZs]
    exact Finset.le_sup (f := fun i => LinearMap.range (C' i)) (Finset.mem_univ 0)
  have hinv : ∀ z ∈ Z0, T' z ∈ Z0 := by
    rw [hZ0]
    rintro _ ⟨x, rfl⟩
    refine ⟨T' x, ?_⟩
    have := LinearMap.congr_fun (hC' 0) x
    simp only [mul_apply_eq_comp] at this
    exact this.symm
  have heig : ∀ μ : k,
      finrank k ↥(LinearMap.ker (T' - algebraMap k _ μ) ⊓ Z0) ≤ mα + 9 * r := by
    intro μ
    obtain ⟨a, ha⟩ : ∃ a, a = algebraMap k (Module.End k E) μ := ⟨_, rfl⟩
    rw [← ha]
    have hrn := finrank_map_add_finrank_inf_ker (T' - a) Z0
    have hmap : rk ((T' - a) * C' 0) = finrank k ↥(Z0.map (T' - a)) := by
      rw [hZ0, Module.End.mul_eq_comp]
      unfold rk
      rw [LinearMap.range_comp]
    have hP : (T - a) * Ĉ 0 = ι ∘ₗ (α - algebraMap k _ μ) ∘ₗ π := by
      apply LinearMap.ext
      intro x
      have h1 := LinearMap.congr_fun hT (π x)
      simp only [LinearMap.comp_apply] at h1
      simp [hĈ, hβ, ha, Module.algebraMap_end_apply, h1]
    have hrP : rk ((T - a) * Ĉ 0) + finrank k (LinearMap.ker (α - algebraMap k _ μ)) =
        finrank k V := by
      rw [hP, rk_comp_comp_eq ι hinj π hsurj, rk_add_finrank_ker]
    have hdiff : (T' - a) * C' 0 - (T - a) * Ĉ 0 =
        (T' - T) * C' 0 + (T - a) * (C' 0 - Ĉ 0) := by
      noncomm_ring
    have hd : rk ((T' - a) * C' 0 - (T - a) * Ĉ 0) ≤ 5 * r := by
      rw [hdiff]
      refine (rk_add_le _ _).trans ?_
      have h1 := rk_mul_le_left (T' - T) (C' 0)
      have h2 := rk_mul_le_right (T - a) (C' 0 - Ĉ 0)
      have h3 := hrC' 0
      omega
    have h := rk_le_rk_add_rk_sub ((T - a) * Ĉ 0) ((T' - a) * C' 0)
    rw [rk_sub_comm] at h
    have := hmα μ
    omega
  obtain ⟨q, hq1, hq2⟩ :=
    exists_aeval_map_half T' Z0 hinv (mα + 9 * r) t heig
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = aeval T' q := ⟨_, rfl⟩
  rw [← hQ] at hq1 hq2
  have hQC : ∀ i, Q * C' i = C' i * Q := fun i => by
    rw [hQ]
    exact aeval_mul_comm_of_mul_comm T' (C' i) (hC' i) q
  obtain ⟨U, hU⟩ : ∃ U, U = LinearMap.range Q := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = U.map π := ⟨_, rfl⟩
  have hCU : ∀ i, U.map (C' i) = (LinearMap.range (C' i)).map Q := fun i => by
    rw [hU, ← LinearMap.range_comp, ← LinearMap.range_comp, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, hQC i]
  have hĈU : ∀ i, U.map (Ĉ i) = (W.map (β i)).map ι := fun i => by
    simp only [hW, hĈ, Submodule.map_comp]
  have hWĈ : finrank k ↥(U.map (Ĉ 0)) = finrank k W := by
    rw [hĈU 0, hβ, Module.End.one_eq_id, Submodule.map_id, finrank_map_of_injective ι hinj]
  have hY1 : finrank k ↥(Z0.map Q) ≤ finrank k W + 4 * r := by
    have h := finrank_map_le_map_add_rk (C' 0) (Ĉ 0) U
    rw [hCU 0, hWĈ, ← hZ0] at h
    have := hrC' 0
    omega
  have hY2 : finrank k W ≤ finrank k ↥(Z0.map Q) + 4 * r := by
    have h := finrank_map_le_map_add_rk (Ĉ 0) (C' 0) U
    rw [hCU 0, hWĈ, rk_sub_comm, ← hZ0] at h
    have := hrC' 0
    omega
  obtain ⟨Ssum, hSsum⟩ : ∃ S, S = Finset.univ.sup fun i => W.map (β i) := ⟨_, rfl⟩
  have hS1 : Ssum.map ι ≤ Finset.univ.sup fun i => U.map (Ĉ i) := by
    rw [hSsum, Submodule.map_le_iff_le_comap]
    refine Finset.sup_le fun i _ => ?_
    refine (Submodule.le_comap_map ι _).trans (Submodule.comap_mono ?_)
    rw [← hĈU i]
    exact Finset.le_sup (f := fun i => U.map (Ĉ i)) (Finset.mem_univ i)
  have hS2 := finrank_sup_map_le Finset.univ Ĉ C' U
  have hS3 : (Finset.univ.sup fun i => U.map (C' i)) ≤ Zs.map Q := by
    refine Finset.sup_le fun i _ => ?_
    rw [hCU i, hZs]
    exact Submodule.map_mono (Finset.le_sup (f := fun i => LinearMap.range (C' i))
      (Finset.mem_univ i))
  have hS4 := finrank_map_le_of_le Q hZ0Zs
  have h4 : ∑ i : Fin 5, rk (Ĉ i - C' i) ≤ ∑ _i : Fin 5, 4 * r :=
    Finset.sum_le_sum fun i _ => (rk_sub_comm (Ĉ i) (C' i)).trans_le (hrC' i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
  have hSfin : finrank k Ssum ≤ finrank k W + 48 * r := by
    have e1 := finrank_map_of_injective ι hinj Ssum
    have e2 := Submodule.finrank_mono hS1
    have e3 := Submodule.finrank_mono hS3
    omega
  refine ⟨W, ?_, by omega, fun i => ?_⟩
  · rcases hq2 with h | h
    · omega
    · omega
  · have hWS : W ≤ Ssum := by
      have := Finset.le_sup (f := fun i => W.map (β i)) (Finset.mem_univ 0)
      rwa [hβ, Module.End.one_eq_id, Submodule.map_id, ← hSsum] at this
    have hβS : W.map (β i) ≤ Ssum := by
      rw [hSsum]
      exact Finset.le_sup (f := fun i => W.map (β i)) (Finset.mem_univ i)
    have := defect_le_of_le (β i) hWS hβS
    omega

end

end B0174
