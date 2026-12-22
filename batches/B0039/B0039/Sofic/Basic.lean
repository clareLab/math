module

public import B0039.Statements.Main

@[expose] public section

namespace B0039

open Filter Topology

noncomputable section

section PermDist

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem permDist_nonneg (σ τ : Equiv.Perm V) : 0 ≤ permDist σ τ := by
  unfold permDist
  positivity

theorem permDist_le_one (σ τ : Equiv.Perm V) : permDist σ τ ≤ 1 := by
  unfold permDist
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · rw [h, Nat.cast_zero, div_zero]
    exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem permDist_self (σ : Equiv.Perm V) : permDist σ σ = 0 := by
  simp [permDist]

theorem permDist_comm (σ τ : Equiv.Perm V) : permDist σ τ = permDist τ σ := by
  unfold permDist
  congr 3
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

theorem permDist_triangle (σ τ ρ : Equiv.Perm V) :
    permDist σ ρ ≤ permDist σ τ + permDist τ ρ := by
  unfold permDist
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun v => σ v ≠ ρ v) ⊆
      (Finset.univ.filter fun v => σ v ≠ τ v) ∪ (Finset.univ.filter fun v => τ v ≠ ρ v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hv ⊢
    by_contra h
    push Not at h
    exact hv (h.1.trans h.2)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem permDist_mul_left (ρ σ τ : Equiv.Perm V) : permDist (ρ * σ) (ρ * τ) = permDist σ τ := by
  unfold permDist
  have h : (Finset.univ.filter fun v => (ρ * σ) v ≠ (ρ * τ) v) =
      Finset.univ.filter fun v => σ v ≠ τ v :=
    Finset.filter_congr fun v _ => ρ.injective.ne_iff
  rw [h]

theorem permDist_mul_right (σ τ ρ : Equiv.Perm V) :
    permDist (σ * ρ) (τ * ρ) = permDist σ τ := by
  unfold permDist
  have h : (Finset.univ.filter fun v => (σ * ρ) v ≠ (τ * ρ) v).card =
      (Finset.univ.filter fun v => σ v ≠ τ v).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp ρ (fun u => if σ u ≠ τ u then 1 else 0)
  rw [h]

theorem permDist_inv (σ τ : Equiv.Perm V) : permDist σ⁻¹ τ⁻¹ = permDist σ τ := by
  calc permDist σ⁻¹ τ⁻¹ = permDist (σ⁻¹ * τ) (τ⁻¹ * τ) := (permDist_mul_right _ _ _).symm
    _ = permDist (σ * (σ⁻¹ * τ)) (σ * (τ⁻¹ * τ)) := (permDist_mul_left _ _ _).symm
    _ = permDist τ σ := by simp
    _ = permDist σ τ := permDist_comm _ _

theorem permDist_one_sub_le (σ τ : Equiv.Perm V) :
    permDist τ 1 - permDist σ τ ≤ permDist σ 1 := by
  have h := permDist_triangle τ σ 1
  rw [permDist_comm τ σ] at h
  linarith

theorem permDist_inv_mul_le (σ' τ' : Equiv.Perm V) :
    permDist σ'⁻¹ τ' = permDist 1 (σ' * τ') := by
  rw [← permDist_mul_left σ' σ'⁻¹ τ', mul_inv_cancel]

end PermDist

theorem permDist_permCongr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (σ τ : Equiv.Perm V) :
    permDist (e.permCongr σ) (e.permCongr τ) = permDist σ τ := by
  unfold permDist
  have h : (Finset.univ.filter fun w => e.permCongr σ w ≠ e.permCongr τ w).card =
      (Finset.univ.filter fun v => σ v ≠ τ v).card := by
    rw [Finset.card_filter, Finset.card_filter]
    have h1 : ∀ w, (if e.permCongr σ w ≠ e.permCongr τ w then (1 : ℕ) else 0) =
        (fun v => if σ v ≠ τ v then (1 : ℕ) else 0) (e.symm w) := by
      intro w
      simp only [Equiv.permCongr_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    calc ∑ w, (if e.permCongr σ w ≠ e.permCongr τ w then (1 : ℕ) else 0)
        = ∑ w, (fun v => if σ v ≠ τ v then (1 : ℕ) else 0) (e.symm w) :=
          Finset.sum_congr rfl fun w _ => h1 w
      _ = ∑ v, if σ v ≠ τ v then (1 : ℕ) else 0 :=
          Equiv.sum_comp e.symm (fun v => if σ v ≠ τ v then (1 : ℕ) else 0)
  rw [h, Fintype.card_congr e]

section Residual

variable {Γ : Type*} [Group Γ]

theorem exists_avoiding [Group.ResiduallyFinite Γ] (S : Finset Γ) :
    ∃ N : FiniteIndexNormalSubgroup Γ, ∀ g ∈ S, g ≠ 1 → g ∉ N := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, fun g hg => by simp at hg⟩
  | insert a S ha ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h1 : a = 1
    · refine ⟨N, fun g hg hg1 => ?_⟩
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact absurd h1 hg1
      · exact hN g hg hg1
    · obtain ⟨H, hH⟩ :=
        Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.1 inferInstance a h1
      refine ⟨N ⊓ H, fun g hg hg1 hgm => ?_⟩
      have hgm' : g ∈ N.toSubgroup ⊓ H.toSubgroup := hgm
      rw [Subgroup.mem_inf] at hgm'
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact hH hgm'.2
      · exact hN g hg hg1 hgm'.1

theorem smul_ne_of_notMem (N : Subgroup Γ) [N.Normal] {g : Γ} (hg : g ∉ N) (x : Γ ⧸ N) :
    g • x ≠ x := by
  induction x using QuotientGroup.induction_on with
  | H y =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, Ne, QuotientGroup.eq]
    intro h
    apply hg
    have h2 : y * ((g * y)⁻¹ * y) * y⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem _ h y
    have e : y * ((g * y)⁻¹ * y) * y⁻¹ = g⁻¹ := by group
    rw [e] at h2
    exact inv_mem_iff.1 h2

end Residual

theorem isSofic_of_residuallyFinite (Γ : Type*) [Group Γ] [Group.ResiduallyFinite Γ] :
    IsSofic Γ := by
  classical
  intro F ε hε
  obtain ⟨N, hN⟩ := exists_avoiding F
  let Q := Γ ⧸ N.toSubgroup
  let _ : Fintype Q := Fintype.ofFinite Q
  have hk : 0 < Fintype.card Q := Fintype.card_pos
  have hk' : Fintype.card Q = (Fintype.card Q - 1) + 1 := (Nat.succ_pred_eq_of_pos hk).symm
  let e : Q ≃ Fin (Fintype.card Q - 1 + 1) := (Fintype.equivFin Q).trans (finCongr hk')
  let ρ : Γ →* Equiv.Perm Q := MulAction.toPermHom Γ Q
  refine ⟨Fintype.card Q - 1, fun g => e.permCongr (ρ g), ?_, ?_, ?_⟩
  · show e.permCongr (ρ 1) = 1
    rw [map_one]
    exact Equiv.permCongr_refl e
  · intro g _ h _
    show permDist (e.permCongr (ρ (g * h))) (e.permCongr (ρ g) * e.permCongr (ρ h)) ≤ ε
    rw [map_mul, show e.permCongr (ρ g * ρ h) = e.permCongr (ρ g) * e.permCongr (ρ h) by
      ext x
      simp [Equiv.Perm.mul_apply], permDist_self]
    exact hε.le
  · intro g hg hg1
    show 1 - ε ≤ permDist (e.permCongr (ρ g)) 1
    have h1 : e.permCongr (1 : Equiv.Perm Q) = 1 := Equiv.permCongr_refl e
    rw [← h1, permDist_permCongr]
    have h2 : permDist (ρ g) 1 = 1 := by
      unfold permDist
      have h3 : (Finset.univ.filter fun x : Q => ρ g x ≠ (1 : Equiv.Perm Q) x) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact smul_ne_of_notMem N.toSubgroup (hN g hg hg1) x
      rw [h3, Finset.card_univ]
      exact div_self (Nat.cast_ne_zero.2 hk.ne')
    rw [h2]
    linarith

section Approximations

variable {Γ : Type*} [Group Γ]

theorem exists_sofic_approximations [Countable Γ] (hΓ : IsSofic Γ) {ι : Type*} [Countable ι]
    (s : ι → Γ) :
    ∃ (m : ℕ → ℕ) (σ : ∀ n, FreeGroup ι →* Equiv.Perm (Fin (m n + 1))) (I : ℕ → Finset ι),
      (∀ n i, i ∉ I n → σ n (FreeGroup.of i) = 1) ∧
      (∀ w, FreeGroup.lift s w = 1 → Tendsto (fun n => permDist (σ n w) 1) atTop (𝓝 0)) ∧
      (∀ w, FreeGroup.lift s w ≠ 1 → Tendsto (fun n => permDist (σ n w) 1) atTop (𝓝 1)) := by
  classical
  obtain ⟨γ, hγ⟩ := exists_surjective_nat Γ
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F : ℕ → Finset Γ := fun n => (Finset.range (n + 1)).image γ
  have hF : ∀ g, ∀ᶠ n in atTop, g ∈ F n := by
    intro g
    obtain ⟨k, rfl⟩ := hγ g
    filter_upwards [eventually_ge_atTop k] with n hn
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hn), rfl⟩
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose m σ' hσ1 hσmul hσfree using fun n => hΓ (F n) (ε n) (hε n)
  let I : ℕ → Finset ι := fun n => (Finset.range n).preimage e he.injOn
  have hI : ∀ i, ∀ᶠ n in atTop, i ∈ I n := by
    intro i
    filter_upwards [eventually_gt_atTop (e i)] with n hn
    exact Finset.mem_preimage.2 (Finset.mem_range.2 hn)
  let σ : ∀ n, FreeGroup ι →* Equiv.Perm (Fin (m n + 1)) := fun n =>
    FreeGroup.lift fun i => if i ∈ I n then σ' n (s i) else 1
  have hσof : ∀ n i, σ n (FreeGroup.of i) = if i ∈ I n then σ' n (s i) else 1 := fun n i =>
    FreeGroup.lift_apply_of
  have hmul : ∀ g h : Γ, ∀ᶠ n in atTop,
      permDist (σ' n g * σ' n h) (σ' n (g * h)) ≤ ε n := by
    intro g h
    filter_upwards [hF g, hF h] with n hg hh
    rw [permDist_comm]
    exact hσmul n g hg h hh
  have hinv : ∀ g : Γ, ∀ᶠ n in atTop, permDist (σ' n g)⁻¹ (σ' n g⁻¹) ≤ ε n := by
    intro g
    filter_upwards [hF g, hF g⁻¹] with n hg hg'
    rw [permDist_inv_mul_le, ← hσ1 n, ← mul_inv_cancel g]
    exact hσmul n g hg g⁻¹ hg'
  have key : ∀ w, Tendsto (fun n => permDist (σ n w) (σ' n (FreeGroup.lift s w))) atTop
      (𝓝 0) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one =>
      simp only [map_one, hσ1, permDist_self]
      exact tendsto_const_nhds
    | of i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hI i] with n hn
      rw [hσof, ite_eq_left hn, FreeGroup.lift_apply_of (f := s), permDist_self]
    | inv_of i ih =>
      have hg : Tendsto (fun n => permDist (σ n (FreeGroup.of i))
          (σ' n (FreeGroup.lift s (FreeGroup.of i))) + ε n) atTop (𝓝 0) := by
        simpa using ih.add hε0
      refine squeeze_zero' (Eventually.of_forall fun n => permDist_nonneg _ _) ?_ hg
      filter_upwards [hinv (s i)] with n hn
      rw [map_inv, map_inv, FreeGroup.lift_apply_of (f := s)]
      have h1 := permDist_triangle (σ n (FreeGroup.of i))⁻¹ (σ' n (s i))⁻¹ (σ' n (s i)⁻¹)
      rw [permDist_inv] at h1
      linarith
    | mul x y ihx ihy =>
      have hg : Tendsto (fun n => permDist (σ n x) (σ' n (FreeGroup.lift s x)) +
          permDist (σ n y) (σ' n (FreeGroup.lift s y)) + ε n) atTop (𝓝 0) := by
        simpa using (ihx.add ihy).add hε0
      refine squeeze_zero' (Eventually.of_forall fun n => permDist_nonneg _ _) ?_ hg
      filter_upwards [hmul (FreeGroup.lift s x) (FreeGroup.lift s y)] with n hn
      rw [map_mul, map_mul]
      have h1 := permDist_triangle (σ n x * σ n y) (σ' n (FreeGroup.lift s x) * σ n y)
        (σ' n (FreeGroup.lift s x * FreeGroup.lift s y))
      have h2 := permDist_triangle (σ' n (FreeGroup.lift s x) * σ n y)
        (σ' n (FreeGroup.lift s x) * σ' n (FreeGroup.lift s y))
        (σ' n (FreeGroup.lift s x * FreeGroup.lift s y))
      rw [permDist_mul_right] at h1
      rw [permDist_mul_left] at h2
      linarith
  refine ⟨m, σ, I, fun n i hi => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hσof, ite_eq_right hi]
  · have h := key w
    simpa only [hw, hσ1] using h
  · have hlow : Tendsto (fun n => 1 - (ε n + permDist (σ n w) (σ' n (FreeGroup.lift s w))))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hε0.add (key w))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Eventually.of_forall fun n => permDist_le_one _ _)
    filter_upwards [hF (FreeGroup.lift s w)] with n hn
    have h1 := hσfree n _ hn hw
    have h2 := permDist_one_sub_le (σ n w) (σ' n (FreeGroup.lift s w))
    linarith

end Approximations

end

end B0039
