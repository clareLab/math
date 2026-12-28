module

public import B0175.Entropy.EveryValue

@[expose] public section

namespace B0175

open Filter Topology MeasureTheory Lueck

instance infinite_freeGroup_two : Infinite (FreeGroup (Fin 2)) :=
  Infinite.of_injective _ pow_injective_of_zero

variable (S : Lueck.Setting)

instance infinite_settingGroup : Infinite S.G :=
  Infinite.of_injective _ (freeEmbedding_injective S)

theorem tendsto_index_inf_K (i : ℕ) :
    Tendsto (fun m => (S.N (m + 2) ⊓ S.K i).index) atTop atTop := by
  have h := ((Setting.congruenceSubgroups S).tendsto_index).comp (tendsto_add_atTop_nat 2)
  refine tendsto_atTop_mono (fun m => ?_) h
  have : (S.N (m + 2) ⊓ S.K i).FiniteIndex :=
    ((Setting.hasPowerIndex_N (S := S) _).inf (Setting.hasPowerIndex_K (S := S) i)).finiteIndex
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    (Subgroup.index_dvd_of_le inf_le_left)

theorem infinite_limitSubspace (i : ℕ) : Infinite (limitSubspace S i) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hfin' : (limitSubspace S i : Set (S.G → S.F)).Finite := Set.toFinite _
  have hK := index_K_pos S i
  have hq := q_sq_pos S
  have hlq := log_q_pos S
  set ε : ℝ := Real.log S.q / ((S.q : ℝ) ^ 2 * (S.K i).index) with hε_def
  have hε : 0 < ε := div_pos hlq (mul_pos hq hK)
  obtain ⟨m, hm⟩ := ((tendsto_index_inf_K S i).eventually_gt_atTop
    ⌈Real.log (Nat.card (limitSubspace S i)) / ε⌉₊).exists
  have hNfin : (S.N (m + 2) ⊓ S.K i).FiniteIndex :=
    ((Setting.hasPowerIndex_N (S := S) _).inf (Setting.hasPowerIndex_K (S := S) i)).finiteIndex
  have hidx : (0 : ℝ) < (S.N (m + 2) ⊓ S.K i).index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hc0 := natCard_fixedGridPolynomials_pos (S := S) (S.N (m + 2) ⊓ S.K i)
  have hlog := log_card_fixedGridPolynomials_div_index S (S.N (m + 2) ⊓ S.K i)
    (inf_le_left.trans (Setting.N_le_H (S := S) (by omega)))
  have hν := inv_index_K_le_ν S m i
  have hcard : Nat.card (fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i)) ≤
      Nat.card (limitSubspace S i) :=
    Nat.card_mono hfin' fun f hf => fixedGridPolynomials_le_limitSubspace (S := S) i m hf
  have hlogc : Real.log (Nat.card (fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i))) =
      Real.log S.q * S.ν (S.N (m + 2) ⊓ S.K i) / (S.q : ℝ) ^ 2 *
        (S.N (m + 2) ⊓ S.K i).index := by
    rw [← hlog]
    field_simp
  have h1 : ε * (S.N (m + 2) ⊓ S.K i).index ≤
      Real.log (Nat.card (fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i))) := by
    rw [hlogc]
    have e : ε = Real.log S.q * (1 / ((S.K i).index : ℝ)) / (S.q : ℝ) ^ 2 := by
      rw [hε_def]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hν hlq.le) hq.le) hidx.le
  have h2 : Real.log (Nat.card (fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i))) ≤
      Real.log (Nat.card (limitSubspace S i)) :=
    Real.log_le_log (by exact_mod_cast hc0) (by exact_mod_cast hcard)
  have h3 : Real.log (Nat.card (limitSubspace S i)) / ε < (S.N (m + 2) ⊓ S.K i).index :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hm)
  have h4 : Real.log (Nat.card (limitSubspace S i)) < ε * (S.N (m + 2) ⊓ S.K i).index := by
    rwa [div_lt_iff₀ hε, mul_comm] at h3
  linarith

theorem crossProjection_comp_crossEmbedding_of_ne {P : Type*} {x y x' y' : P} (hx : x ≠ x')
    (hy : y ≠ y') : (crossProjection S x' y').comp (crossEmbedding S x y) = 1 :=
  Monoid.Coprod.hom_ext
    (MonoidHom.ext fun t => by
      simpa [Setting.u₁] using crossProjection_crossEmbedding_u₁ S hx (Multiplicative.toAdd t))
    (MonoidHom.ext fun t => by
      simpa [Setting.u₂] using crossProjection_crossEmbedding_u₂ S hy (Multiplicative.toAdd t))

theorem conj_notMem_range_positionEmbedding (s : FreeGroup (Fin 2)) {a : S.G} (ha : a ≠ 1) :
    (Monoid.Coprod.inr (FreeGroup.of 0) : ExtendedGroup S) * positionEmbedding S s a *
      (Monoid.Coprod.inr (FreeGroup.of 0))⁻¹ ∉ (positionEmbedding S s).range := by
  rintro ⟨b, hb⟩
  have h := congrArg (semidirectDecomposition S) hb
  have hΦ := fun g => DFunLike.congr_fun (semidirectDecomposition_comp_positionEmbedding S s) g
  simp only [MonoidHom.comp_apply] at hΦ
  have hinr : semidirectDecomposition S (Monoid.Coprod.inr (FreeGroup.of 0)) =
      SemidirectProduct.inr (FreeGroup.of 0) := by
    simp [semidirectDecomposition]
  rw [map_mul, map_mul, map_inv, hΦ, hΦ, hinr, ← map_inv SemidirectProduct.inr,
    ← SemidirectProduct.inl_aut] at h
  have h' := SemidirectProduct.inl_injective h
  rw [labelAction_apply] at h'
  have hp := congrArg (crossProjection S 1 s) h'
  have e1 := DFunLike.congr_fun (crossProjection_comp_crossEmbedding S (1 : FreeGroup (Fin 2)) s)
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at e1
  rw [e1, ← MonoidHom.comp_apply (crossProjection S 1 s),
    crossProjection_comp_labelTranslation, ← MonoidHom.comp_apply,
    crossProjection_comp_crossEmbedding_of_ne S] at hp
  · rw [MonoidHom.one_apply] at hp
    subst hp
    rw [map_one] at h'
    have h2 := congrArg (labelTranslation S (FreeGroup.of 0)⁻¹) h'
    rw [map_one, ← MonoidHom.comp_apply (labelTranslation S _), labelTranslation_comp,
      inv_mul_cancel, labelTranslation_one, MonoidHom.id_apply] at h2
    apply ha
    have h3 := congrArg (crossProjection S 1 s) h2
    rw [e1, map_one] at h3
    exact h3.symm
  · intro h1
    have : (FreeGroup.of (0 : Fin 2))⁻¹ = 1 := by simpa using h1.symm
    exact FreeGroup.of_ne_one 0 (inv_eq_one.1 this)
  · intro h1
    have : (FreeGroup.of (0 : Fin 2))⁻¹ = 1 := by
      have := congrArg (· * s⁻¹) h1
      simpa using this.symm
    exact FreeGroup.of_ne_one 0 (inv_eq_one.1 this)


variable {Γ : Type*} [Group Γ] {θ : ExtendedGroup S →* Γ} (hθ : Function.Injective θ)

theorem infinite_limitFactor (k : ℕ) : Infinite (limitFactor S hθ k) := by
  have := infinite_limitSubspace S (levelIndex S k)
  let e := Equiv.subtypeEquiv (Equiv.ofBijective _ (transportMap_bijective
    (positionSubgroup S θ k) (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ k))
    (fieldCoordinates S))) (q := fun f => f ∈ limitSubspace S (levelIndex S k)) fun _ => Iff.rfl
  exact Infinite.of_injective e.symm e.symm.injective

include hθ in
theorem exists_conj_notMem (g : Γ) (hg : g ≠ 1) :
    ∃ c : Γ, c⁻¹ * g * c ∉ positionSubgroup S θ 0 := by
  by_cases hL : g ∈ positionSubgroup S θ 0
  · obtain ⟨a, rfl⟩ := hL
    have ha : a ≠ 1 := by
      rintro rfl
      exact hg (map_one _)
    refine ⟨(θ (Monoid.Coprod.inr (FreeGroup.of 0)))⁻¹, ?_⟩
    rintro ⟨b, hb⟩
    apply conj_notMem_range_positionEmbedding S _ ha
    refine ⟨b, hθ ?_⟩
    simp only [MonoidHom.comp_apply, inv_inv] at hb
    simp only [map_mul, map_inv]
    exact hb
  · exact ⟨1, by simpa using hL⟩

variable (θ) in
open Classical in
noncomputable def cosetConfiguration (c : Γ) :
    (positionSubgroup S θ 0 → Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p) →+
      (Γ → ℕ → ZMod S.p) where
  toFun y h n := if hh : c⁻¹ * h ∈ positionSubgroup S θ 0 then
    (if hn : n < Module.finrank (ZMod S.p) S.F then y ⟨c⁻¹ * h, hh⟩ ⟨n, hn⟩ else 0) else 0
  map_zero' := by
    funext h n
    simp
  map_add' y y' := by
    funext h n
    dsimp only [Pi.add_apply]
    split_ifs <;> simp

theorem cosetConfiguration_apply_mem (c : Γ) (y) (l : positionSubgroup S θ 0)
    (t : Fin (Module.finrank (ZMod S.p) S.F)) :
    cosetConfiguration S θ c y (c * l) t = y l t := by
  simp [cosetConfiguration]

theorem cosetConfiguration_apply_notMem (c : Γ) (y) {h : Γ}
    (hh : c⁻¹ * h ∉ positionSubgroup S θ 0) (n : ℕ) : cosetConfiguration S θ c y h n = 0 := by
  simp [cosetConfiguration, hh]

theorem cosetConfiguration_mem (c : Γ) {y} (hy : y ∈ limitFactor S hθ 0) :
    cosetConfiguration S θ c y ∈ limitSubshift S hθ := by
  classical
  intro k g'
  by_cases hk : k = 0
  · subst hk
    by_cases hg : c⁻¹ * g' ∈ positionSubgroup S θ 0
    · have e : (fun l : positionSubgroup S θ 0 =>
          blockCoordinates (Module.finrank (ZMod S.p) S.F) 0
            (cosetConfiguration S θ c y (g' * l))) =
          fun l => y (⟨c⁻¹ * g', hg⟩ * l) := by
        funext l t
        have hm : c⁻¹ * (g' * l) ∈ positionSubgroup S θ 0 := by
          rw [← mul_assoc]
          exact mul_mem hg l.2
        have e2 : (⟨c⁻¹ * (g' * l), hm⟩ : positionSubgroup S θ 0) = ⟨c⁻¹ * g', hg⟩ * l :=
          Subtype.ext (mul_assoc _ _ _).symm
        simp only [blockCoordinates_apply, zero_mul, zero_add, cosetConfiguration,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, dite_eq_left hm, dite_eq_left t.2, e2,
          Fin.eta]
      rw [e]
      exact shift_mem_limitFactor S hθ 0 _ hy
    · have e : (fun l : positionSubgroup S θ 0 =>
          blockCoordinates (Module.finrank (ZMod S.p) S.F) 0
            (cosetConfiguration S θ c y (g' * l))) = 0 := by
        funext l t
        have hm : c⁻¹ * (g' * l) ∉ positionSubgroup S θ 0 := by
          intro hm
          apply hg
          have := mul_mem hm (inv_mem l.2)
          simpa [mul_assoc] using this
        simp only [blockCoordinates_apply, cosetConfiguration_apply_notMem S c y hm]
        rfl
      rw [e]
      exact zero_mem _
  · have e : (fun l : positionSubgroup S θ k =>
        blockCoordinates (Module.finrank (ZMod S.p) S.F) k
          (cosetConfiguration S θ c y (g' * l))) = 0 := by
      funext l t
      have hn : ¬(k * Module.finrank (ZMod S.p) S.F + t < Module.finrank (ZMod S.p) S.F) := by
        have : Module.finrank (ZMod S.p) S.F ≤ k * Module.finrank (ZMod S.p) S.F :=
          Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk)
        omega
      simp [blockCoordinates_apply, cosetConfiguration, hn]
    rw [e]
    exact zero_mem _

noncomputable def shiftFixedPoints {Λ : Type*} [Group Λ] (g : Λ) (A : Type*) [AddCommGroup A] :
    AddSubgroup (Λ → A) where
  carrier := {x | ∀ h, x (g⁻¹ * h) = x h}
  add_mem' hx hy h := by simp [hx h, hy h]
  zero_mem' _ := rfl
  neg_mem' hx h := by simp [hx h]

theorem eq_zero_of_cosetConfiguration_mem {g c : Γ}
    (hc : c⁻¹ * g * c ∉ positionSubgroup S θ 0) {y}
    (hy : cosetConfiguration S θ c y ∈ shiftFixedPoints g (ℕ → ZMod S.p)) : y = 0 := by
  funext l t
  have h := congrFun (hy (g * (c * l))) t
  rw [inv_mul_cancel_left, cosetConfiguration_apply_mem] at h
  rw [h, cosetConfiguration_apply_notMem]
  · rfl
  · intro hm
    apply hc
    have := mul_mem hm (inv_mem l.2)
    simpa [mul_assoc] using this

theorem measurableSet_shiftFixedPoints [Countable Γ] (g : Γ) :
    MeasurableSet (shiftFixedPoints g (ℕ → ZMod S.p) : Set (Γ → ℕ → ZMod S.p)) := by
  have e : (shiftFixedPoints g (ℕ → ZMod S.p) : Set (Γ → ℕ → ZMod S.p)) =
      ⋂ h, ⋂ n, {x | x (g⁻¹ * h) n = x h n} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hx h n => congrFun (hx h) n, fun hx h => funext (hx h)⟩
  rw [e]
  refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun n => ?_
  exact measurableSet_eq_fun ((measurable_pi_apply n).comp (measurable_pi_apply _))
    ((measurable_pi_apply n).comp (measurable_pi_apply _))

theorem relIndex_shiftFixedPoints {g : Γ} (hg : g ≠ 1) :
    (shiftFixedPoints g (ℕ → ZMod S.p)).relIndex (limitSubshift S hθ) = 0 := by
  obtain ⟨c, hc⟩ := exists_conj_notMem S hθ g hg
  have := infinite_limitFactor S hθ 0
  have hinf : Infinite (limitSubshift S hθ ⧸
      (shiftFixedPoints g (ℕ → ZMod S.p)).addSubgroupOf (limitSubshift S hθ)) := by
    refine Infinite.of_injective (fun y : limitFactor S hθ 0 =>
      (QuotientAddGroup.mk ⟨cosetConfiguration S θ c y, cosetConfiguration_mem S hθ c y.2⟩ :
        limitSubshift S hθ ⧸
          (shiftFixedPoints g (ℕ → ZMod S.p)).addSubgroupOf (limitSubshift S hθ))) ?_
    intro y y' h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have h' : cosetConfiguration S θ c (-(y : _) + y') ∈ shiftFixedPoints g (ℕ → ZMod S.p) := by
      simpa using h
    have h0 := eq_zero_of_cosetConfiguration_mem S hc h'
    exact Subtype.ext (neg_add_eq_zero.1 h0)
  exact Nat.card_eq_zero_of_infinite

theorem essentially_free_of_embedding [Countable Γ] {μ : Measure (Γ → ℕ → ZMod S.p)}
    [IsProbabilityMeasure μ] (hinv : ∀ y ∈ limitSubshift S hθ, μ.map (fun x => x + y) = μ)
    {g : Γ} (hg : g ≠ 1) : μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0 :=
  measure_eq_zero_of_relIndex_eq_zero hinv (measurableSet_shiftFixedPoints S g)
    (relIndex_shiftFixedPoints S hθ hg)

end B0175
