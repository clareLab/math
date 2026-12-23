module

public import B0080.Kazhdan.Complex
public import GroupApproximation.Kazhdan.KazhdanFixedSpace

@[expose] public section

namespace B0080

open GroupApproximation KazhdanFixedSpace

variable {G P : Type} [Group G] [Group P]

def leftFactor : G →* (MonoidHom.snd G P).ker :=
  (MonoidHom.inl G P).codRestrict _ fun _ => MonoidHom.mem_ker.mpr rfl

theorem representation_mul_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : G × P →* (E ≃ₗᵢ[ℝ] E)) (x y : G × P) (v : E) : ρ (x * y) v = ρ x (ρ y v) := by
  rw [map_mul]
  rfl

theorem hasKazhdanPropertyT_prod [Finite P] (h : HasKazhdanPropertyT.{0, 0} G) :
    HasKazhdanPropertyT.{0, 0} (G × P) := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨Q, ε, hpair⟩ := h
  have hε := hpair.1
  refine ⟨Q.image (MonoidHom.inl G P) ∪ Finset.univ.image (MonoidHom.inr G P),
    min (ε / 2) (1 / 4), ⟨lt_min (by linarith) (by norm_num), ?_⟩⟩
  intro E _ _ _ ρ ξ hξ hnear
  set H := (MonoidHom.snd G P).ker
  set a : E := (fixedProjection ρ H ξ : E) with ha_def
  set m : E := subgroupMovingProjection ρ H ξ with hm_def
  have hξam : ξ = a + m := by
    rw [hm_def, ha_def, subgroupMovingProjection_eq_sub_fixedProjection]
    abel
  have hafix : ∀ g : G, ρ (MonoidHom.inl G P g) a = a := fun g =>
    fixedProjection_mem ρ H ξ ⟨MonoidHom.inl G P g, MonoidHom.mem_ker.mpr rfl⟩
  have hnearl : ∀ q ∈ Q, ‖ρ (MonoidHom.inl G P q) ξ - ξ‖ < ε / 2 := fun q hq =>
    (hnear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))).trans_le
      (min_le_left _ _)
  have hnearr : ∀ c : P, ‖ρ (MonoidHom.inr G P c) ξ - ξ‖ < 1 / 4 := fun c =>
    (hnear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).trans_le
      (min_le_right _ _)
  have hm : ‖m‖ < 1 / 2 := by
    by_contra hge
    replace hge := not_lt.mp hge
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hge
      norm_num at hge
    have : CompleteSpace (subgroupMovingSubspace ρ H) :=
      (Submodule.isClosed_orthogonal (fixedSubspace ρ H)).completeSpace_coe
    let ρ' := (subgroupMovingRepresentation ρ H).comp (leftFactor (G := G) (P := P))
    have hno : IsKazhdanPair.HasNoInvariantVectors G ρ' := by
      intro y hy
      refine subgroupMovingRepresentation_hasNoInvariantVectors ρ H y fun x => ?_
      obtain ⟨⟨g, c⟩, hgc⟩ := x
      have hc : c = 1 := MonoidHom.mem_ker.mp hgc
      subst hc
      exact hy g
    obtain ⟨q, hq, hmove⟩ := hpair.exists_moved_mul_norm_of_noInvariant ρ' hno
      ⟨m, subgroupMovingProjection_mem ρ H ξ⟩ fun h0 => hm0 (congrArg Subtype.val h0)
    have e : ρ (MonoidHom.inl G P q) ξ - ξ = ρ (MonoidHom.inl G P q) m - m := by
      rw [hξam, map_add, hafix]
      abel
    have hmove' : ε * ‖m‖ ≤ ‖ρ (MonoidHom.inl G P q) m - m‖ := hmove
    have := hnearl q hq
    rw [e] at this
    nlinarith
  have ha : 1 / 2 < ‖a‖ := by
    have h1 := norm_sub_norm_le ξ m
    rw [hξam, add_sub_cancel_right] at h1
    rw [← hξam, hξ] at h1
    linarith
  have hc : ∀ c : P, ‖ρ (MonoidHom.inr G P c) a - a‖ < 1 / 4 := by
    intro c
    have e : ρ (MonoidHom.inr G P c) a - a =
        (fixedProjection ρ H (ρ (MonoidHom.inr G P c) ξ - ξ) : E) := by
      rw [map_sub, Submodule.coe_sub, fixedProjection_equivariant_of_normal]
    rw [e]
    refine lt_of_le_of_lt ?_ (hnearr c)
    have h2 := norm_sq_fixedProjection_add_movingProjection ρ H (ρ (MonoidHom.inr G P c) ξ - ξ)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    nlinarith [sq_nonneg ‖subgroupMovingProjection ρ H (ρ (MonoidHom.inr G P c) ξ - ξ)‖]
  set η : E := ∑ c : P, ρ (MonoidHom.inr G P c) a
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hη : η ≠ 0 := by
    have h1 : ‖η - (Fintype.card P : ℝ) • a‖ ≤ Fintype.card P * (1 / 4) := by
      have e : η - (Fintype.card P : ℝ) • a = ∑ c : P, (ρ (MonoidHom.inr G P c) a - a) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ]
      rw [e]
      calc ‖∑ c : P, (ρ (MonoidHom.inr G P c) a - a)‖
          ≤ ∑ c : P, ‖ρ (MonoidHom.inr G P c) a - a‖ := norm_sum_le _ _
        _ ≤ ∑ _c : P, (1 / 4 : ℝ) := Finset.sum_le_sum fun c _ => (hc c).le
        _ = Fintype.card P * (1 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    intro h0
    rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
    nlinarith
  have hinr : ∀ c' : P, ρ (MonoidHom.inr G P c') η = η := by
    intro c'
    simp only [η, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c') _ _ fun c => ?_
    rw [← representation_mul_apply, ← map_mul]
    rfl
  have hinl : ∀ g : G, ρ (MonoidHom.inl G P g) η = η := by
    intro g
    simp only [η, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← representation_mul_apply, ((MonoidHom.commute_inl_inr g c).eq),
      representation_mul_apply, hafix]
  refine ⟨η, hη, fun x => ?_⟩
  rw [show x = MonoidHom.inl G P x.1 * MonoidHom.inr G P x.2 from Prod.ext (by simp) (by simp),
    representation_mul_apply, hinr, hinl]

theorem hasPropertyT_prod [Finite P] (h : HasKazhdanPropertyT.{0, 0} G) : HasPropertyT (G × P) :=
  hasPropertyT_of_real (hasKazhdanPropertyT_prod h)

end B0080
