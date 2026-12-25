module

public import B0079.Rank.Split

@[expose] public section

namespace B0079

open Module

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y] {ι : Type*}

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem imageSum_bot_sup (M : ι → X →ₗ[K] Y) (W : Submodule K Y) : imageSum M ⊥ ⊔ W = W :=
  le_antisymm (sup_le (imageSum_le_iff.2 fun a x hx => by
    rw [Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact W.zero_mem) le_rfl) le_sup_right

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem imageSum_sup (M : ι → X →ₗ[K] Y) (U U' : Submodule K X) :
    imageSum M (U ⊔ U') = imageSum M U ⊔ imageSum M U' := by
  simp only [imageSum, Submodule.map_sup, iSup_sup_eq]

theorem ncRank_mkQ_eq_iff (M : ι → X →ₗ[K] Y) (W : Submodule K Y) :
    ncRank (fun a => W.mkQ ∘ₗ M a) = finrank K X ↔
      ∀ U : Submodule K X, finrank K U + finrank K W ≤ finrank K ↥(imageSum M U ⊔ W) := by
  constructor
  · intro h U
    have h1 := finrank_le_of_ncRank_eq h U
    rw [imageSum_comp] at h1
    have h2 := finrank_map_mkQ_add (imageSum M U) W
    omega
  · intro h
    refine ncRank_eq_of_finrank_le fun U => ?_
    rw [imageSum_comp]
    have h1 := h U
    have h2 := finrank_map_mkQ_add (imageSum M U) W
    omega

theorem finrank_sup_tight (M : ι → X →ₗ[K] Y) (W : Submodule K Y)
    (hW : ∀ U : Submodule K X, finrank K U + finrank K W ≤ finrank K ↥(imageSum M U ⊔ W))
    {U U' : Submodule K X}
    (hU : finrank K ↥(imageSum M U ⊔ W) = finrank K U + finrank K W)
    (hU' : finrank K ↥(imageSum M U' ⊔ W) = finrank K U' + finrank K W) :
    finrank K ↥(imageSum M (U ⊔ U') ⊔ W) = finrank K ↥(U ⊔ U') + finrank K W := by
  have e1 : imageSum M (U ⊔ U') ⊔ W = (imageSum M U ⊔ W) ⊔ (imageSum M U' ⊔ W) := by
    rw [imageSum_sup, sup_sup_sup_comm, sup_idem]
  have e2 : imageSum M (U ⊓ U') ⊔ W ≤ (imageSum M U ⊔ W) ⊓ (imageSum M U' ⊔ W) :=
    le_inf (sup_le_sup_right (imageSum_mono M inf_le_left) W)
      (sup_le_sup_right (imageSum_mono M inf_le_right) W)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (imageSum M U ⊔ W) (imageSum M U' ⊔ W)
  have h2 := Submodule.finrank_mono e2
  have h3 := hW (U ⊓ U')
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have h5 := hW (U ⊔ U')
  rw [e1] at h5 ⊢
  omega

omit [FiniteDimensional K X] in
theorem finrank_sup_span_singleton (W : Submodule K Y) {y : Y} (hy : y ∉ W) :
    finrank K ↥(W ⊔ K ∙ y) = finrank K W + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ y)
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ W.zero_mem)
  have hinf : W ⊓ (K ∙ y) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨hzW, hzy⟩ := Submodule.mem_inf.1 hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hzy
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((W.smul_mem_iff hc).1 hzW) hy
  rw [hinf, finrank_bot, finrank_span_singleton hy0] at h
  omega

theorem exists_mkQ_step (M : ι → X →ₗ[K] Y) (W : Submodule K Y)
    (hW : ∀ U : Submodule K X, finrank K U + finrank K W ≤ finrank K ↥(imageSum M U ⊔ W))
    (hlt : ∀ U : Submodule K X, finrank K U + finrank K W < finrank K Y) :
    ∃ y : Y, y ∉ W ∧ ∀ U : Submodule K X,
      finrank K U + finrank K ↥(W ⊔ K ∙ y) ≤ finrank K ↥(imageSum M U ⊔ (W ⊔ K ∙ y)) := by
  by_contra hcon
  push Not at hcon
  set b := Module.finBasis K Y
  have hk : ∀ k, ∃ U : Submodule K X,
      finrank K ↥(imageSum M U ⊔ W) = finrank K U + finrank K W ∧ b k ∈ imageSum M U ⊔ W := by
    intro k
    by_cases hbk : b k ∈ W
    · exact ⟨⊥, by rw [imageSum_bot_sup, finrank_bot, zero_add], Submodule.mem_sup_right hbk⟩
    · obtain ⟨U, hU⟩ := hcon (b k) hbk
      have h1 := hW U
      have h2 := finrank_sup_span_singleton W hbk
      have hle : imageSum M U ⊔ W ≤ imageSum M U ⊔ (W ⊔ K ∙ b k) :=
        sup_le_sup_left le_sup_left _
      have h3 := Submodule.finrank_mono hle
      have heq : imageSum M U ⊔ W = imageSum M U ⊔ (W ⊔ K ∙ b k) :=
        Submodule.eq_of_le_of_finrank_eq hle (by omega)
      refine ⟨U, by omega, ?_⟩
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  choose U hU using hk
  have htight : ∀ s : Finset (Fin (finrank K Y)),
      finrank K ↥(imageSum M (s.sup U) ⊔ W) = finrank K ↥(s.sup U) + finrank K W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (∅ : Finset (Fin (finrank K Y))).sup U = ⊥ := Finset.sup_empty
      rw [e, imageSum_bot_sup, finrank_bot, zero_add]
    | insert k s hk ih =>
      rw [Finset.sup_insert]
      exact finrank_sup_tight M W hW (hU k).1 ih
  have htop : imageSum M (Finset.univ.sup U) ⊔ W = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact sup_le_sup_right (imageSum_mono M (Finset.le_sup (Finset.mem_univ k))) W (hU k).2
  have h1 := htight Finset.univ
  rw [htop, finrank_top] at h1
  have h2 := hlt (Finset.univ.sup U)
  omega

theorem exists_square_quotient (M : ι → X →ₗ[K] Y) (hM : ncRank M = finrank K X) :
    ∃ W : Submodule K Y, finrank K (Y ⧸ W) = finrank K X ∧
      ncRank (fun a => W.mkQ ∘ₗ M a) = finrank K X := by
  suffices h : ∀ n, ∀ W : Submodule K Y, finrank K Y - finrank K W = n →
      (∀ U : Submodule K X, finrank K U + finrank K W ≤ finrank K ↥(imageSum M U ⊔ W)) →
      ∃ W : Submodule K Y, finrank K (Y ⧸ W) = finrank K X ∧
        ncRank (fun a => W.mkQ ∘ₗ M a) = finrank K X by
    refine h _ ⊥ rfl fun U => ?_
    have e : imageSum M U ⊔ (⊥ : Submodule K Y) = imageSum M U :=
      le_antisymm (sup_le le_rfl bot_le) le_sup_left
    rw [e, finrank_bot, add_zero]
    exact finrank_le_of_ncRank_eq hM U
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW
    have hq : finrank K (Y ⧸ W) + finrank K W = finrank K Y :=
      Submodule.finrank_quotient_add_finrank W
    by_cases hlt : finrank K X + finrank K W < finrank K Y
    · obtain ⟨y, hy, hy'⟩ := exists_mkQ_step M W hW fun U => by
        have := Submodule.finrank_le U
        omega
      have h1 := finrank_sup_span_singleton W hy
      have h2 := Submodule.finrank_le (W ⊔ K ∙ y)
      exact ih (finrank K Y - finrank K ↥(W ⊔ K ∙ y)) (by omega) _ rfl hy'
    · refine ⟨W, ?_, (ncRank_mkQ_eq_iff M W).2 hW⟩
      have h1 := hW ⊤
      rw [finrank_top] at h1
      have h2 := Submodule.finrank_le (imageSum M ⊤ ⊔ W)
      omega

end B0079
