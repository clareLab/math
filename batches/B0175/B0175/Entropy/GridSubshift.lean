module

public import B0175.Entropy.Closed

@[expose] public section

namespace B0175

open Filter Topology

variable (S : Lueck.Setting) {G B : Type*} [Group G] [AddCommGroup B]

open Classical in
noncomputable def gridWindow : Finset S.G :=
  Finset.univ.image S.u₁ ∪ Finset.univ.image S.u₂

theorem u₁_mem_gridWindow (t : S.F) : S.u₁ t ∈ gridWindow S := by
  classical
  unfold gridWindow
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))

theorem u₂_mem_gridWindow (t : S.F) : S.u₂ t ∈ gridWindow S := by
  classical
  unfold gridWindow
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))

section Transport

variable {L : Subgroup G} (e : S.G ≃* L) (b : B ≃+ S.F)

open Classical in
noncomputable def transportWindow : Finset L :=
  (gridWindow S).image e

theorem mem_transportWindow (g : S.G) (hg : g ∈ gridWindow S) : e g ∈ transportWindow S e := by
  classical
  unfold transportWindow
  exact Finset.mem_image_of_mem _ hg

def transportPattern : AddSubgroup (transportWindow S e → B) where
  carrier := {ψ | (fun t => b (ψ ⟨e (S.u₁ t), mem_transportWindow S e _ (u₁_mem_gridWindow S t)⟩)) ∈
      Lueck.degreeAtMost S.F S.d ∧
    (fun t => b (ψ ⟨e (S.u₂ t), mem_transportWindow S e _ (u₂_mem_gridWindow S t)⟩)) ∈
      Lueck.degreeAtMost S.F S.d}
  add_mem' {ψ ψ'} h h' := by
    refine ⟨?_, ?_⟩
    · have e1 := add_mem h.1 h'.1
      convert e1 using 1
      funext t
      simp
    · have e1 := add_mem h.2 h'.2
      convert e1 using 1
      funext t
      simp
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · convert zero_mem (Lueck.degreeAtMost S.F S.d) using 1
      funext t
      simp
    · convert zero_mem (Lueck.degreeAtMost S.F S.d) using 1
      funext t
      simp
  neg_mem' {ψ} h := by
    refine ⟨?_, ?_⟩
    · have e1 := neg_mem h.1
      convert e1 using 1
      funext t
      simp
    · have e1 := neg_mem h.2
      convert e1 using 1
      funext t
      simp

theorem finiteTypeSubshift_transportPattern :
    finiteTypeSubshift L (transportWindow S e) (transportPattern S e b) =
      (transport L e b (gridPolynomials S).toAddSubgroup : Set (L → B)) := by
  ext y
  constructor
  · intro h g
    have h1 := h (e g)
    simp only [transportMap_apply, map_mul]
    exact h1
  · intro h l
    have h1 := h (e.symm l)
    simp only [transportMap_apply, map_mul, MulEquiv.apply_symm_apply] at h1
    exact h1

theorem natCard_transport (Y : AddSubgroup (S.G → S.F)) :
    Nat.card (transport L e b Y) = Nat.card Y :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ (transportMap_bijective L e b))
    fun _ => Iff.rfl)

theorem natCard_periodicPoints_finiteType (N : Subgroup G) :
    Nat.card (periodicPoints L N
      (finiteTypeSubshift L (transportWindow S e) (transportPattern S e b))) =
      Nat.card (fixedGridPolynomials S (N.comap (L.subtype.comp e.toMonoidHom))) := by
  rw [finiteTypeSubshift_transportPattern, natCard_periodicPoints_transport]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

end Transport

variable {S}

theorem comap_ofInjective_eq {θ : S.G →* G} (hθ : Function.Injective θ) (N : Subgroup G) :
    N.comap (θ.range.subtype.comp (MonoidHom.ofInjective hθ).toMonoidHom) = N.comap θ := by
  ext g
  simp [MonoidHom.ofInjective_apply]

theorem natCard_fixedGridPolynomials_pos (N : Subgroup S.G) [N.Normal] [N.FiniteIndex] :
    0 < Nat.card (fixedGridPolynomials S N) := by
  rw [natCard_fixedGridPolynomials]
  exact pow_pos (by rw [Lueck.Setting.q]; exact pow_pos (Nat.pos_of_ne_zero S.h_ne_zero) 2) _

theorem natCard_fixedGridPolynomials_mono {N N' : Subgroup S.G} [N.Normal] [N.FiniteIndex]
    [N'.Normal] [N'.FiniteIndex] (h : N' ≤ N) :
    Nat.card (fixedGridPolynomials S N) ≤ Nat.card (fixedGridPolynomials S N') := by
  have hfin : (fixedGridPolynomials S N' : Set (S.G → S.F)).Finite :=
    Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (natCard_fixedGridPolynomials_pos N').ne')
  exact Nat.card_mono hfin (fixedGridPolynomials_mono h)

section Chain

variable {θ : S.G →* G} (hθ : Function.Injective θ) (b : B ≃+ S.F) {c : ℕ → Subgroup G}
  {β : ℕ → ℕ} (hc : ∀ j, (c j).comap θ = S.N (j + 2) ⊓ S.K (β j))

include hc in
theorem log_card_periodicPoints_finiteType_div_index (j : ℕ) :
    Real.log (Nat.card (periodicPoints θ.range (c j)
      (finiteTypeSubshift θ.range (transportWindow S (MonoidHom.ofInjective hθ))
        (transportPattern S (MonoidHom.ofInjective hθ) b)))) /
          ((c j).subgroupOf θ.range).index =
      Real.log S.q * S.ν (S.N (j + 2) ⊓ S.K (β j)) / (S.q : ℝ) ^ 2 := by
  rw [natCard_periodicPoints_finiteType,
    index_subgroupOf_eq_index_comap (e := MonoidHom.ofInjective hθ), comap_ofInjective_eq, hc]
  exact log_card_fixedGridPolynomials_div_index S _
    (inf_le_left.trans (Lueck.Setting.N_le_H (Nat.le_add_left 2 j)))

open Classical in
noncomputable def lowerApproximant (i j : ℕ) : AddSubgroup (θ.range → B) :=
  if i ≤ β j then transport θ.range (MonoidHom.ofInjective hθ) b
    (fixedGridPolynomials S (S.N (j + 2) ⊓ S.K i)).toAddSubgroup else ⊥

include hc in
theorem log_card_lowerApproximant_div_index {i j : ℕ} (h : i ≤ β j) :
    Real.log (Nat.card (lowerApproximant (β := β) hθ b i j)) / ((c j).subgroupOf θ.range).index =
      Real.log (Nat.card (fixedGridPolynomials S (S.N (j + 2) ⊓ S.K i))) /
        (S.N (j + 2) ⊓ S.K (β j)).index := by
  rw [index_subgroupOf_eq_index_comap (e := MonoidHom.ofInjective hθ), comap_ofInjective_eq, hc]
  unfold lowerApproximant
  rw [ite_eq_left h, natCard_transport]
  rfl

include hc in
theorem tendsto_upper_of_eventually_eq {i : ℕ} (hβ : ∀ᶠ j in atTop, β j = i) {a : ℝ}
    (ha : Tendsto (fun m => S.ν (S.N (m + 2) ⊓ S.K i)) atTop (𝓝 a)) :
    Tendsto (fun j => Real.log (Nat.card (periodicPoints θ.range (c j)
      (finiteTypeSubshift θ.range (transportWindow S (MonoidHom.ofInjective hθ))
        (transportPattern S (MonoidHom.ofInjective hθ) b)))) /
          ((c j).subgroupOf θ.range).index) atTop
      (𝓝 (Real.log S.q * a / (S.q : ℝ) ^ 2)) := by
  refine ((ha.const_mul (Real.log S.q)).div_const ((S.q : ℝ) ^ 2)).congr' ?_
  filter_upwards [hβ] with j hj
  rw [log_card_periodicPoints_finiteType_div_index hθ b hc j, hj]

include hc in
theorem tendsto_upper_of_tendsto_atTop (hβ : Tendsto β atTop atTop) :
    Tendsto (fun j => Real.log (Nat.card (periodicPoints θ.range (c j)
      (finiteTypeSubshift θ.range (transportWindow S (MonoidHom.ofInjective hθ))
        (transportPattern S (MonoidHom.ofInjective hθ) b)))) /
          ((c j).subgroupOf θ.range).index) atTop (𝓝 0) := by
  have h := ((tendsto_ν_inf_K_zero S hβ (m := fun j => j + 2)
    fun j => Nat.le_add_left 2 j).const_mul
    (Real.log S.q)).div_const ((S.q : ℝ) ^ 2)
  rw [mul_zero, zero_div] at h
  refine h.congr fun j => ?_
  rw [log_card_periodicPoints_finiteType_div_index hθ b hc j]

include hc in
theorem tendsto_lower_of_eventually_eq {i : ℕ} (hβ : ∀ᶠ j in atTop, β j = i) {a : ℝ}
    (ha : Tendsto (fun m => S.ν (S.N (m + 2) ⊓ S.K i)) atTop (𝓝 a)) :
    Tendsto (fun j => Real.log (Nat.card (lowerApproximant (β := β) hθ b i j)) /
      ((c j).subgroupOf θ.range).index) atTop (𝓝 (Real.log S.q * a / (S.q : ℝ) ^ 2)) := by
  refine ((ha.const_mul (Real.log S.q)).div_const ((S.q : ℝ) ^ 2)).congr' ?_
  filter_upwards [hβ] with j hj
  rw [log_card_lowerApproximant_div_index hθ b hc hj.ge, hj,
    log_card_fixedGridPolynomials_div_index S (S.N (j + 2) ⊓ S.K i)
      (inf_le_left.trans (Lueck.Setting.N_le_H (Nat.le_add_left 2 j)))]

include hc in
theorem tendsto_lower_of_tendsto_atTop (i : ℕ) (hβ : Tendsto β atTop atTop) :
    Tendsto (fun j => Real.log (Nat.card (lowerApproximant (β := β) hθ b i j)) /
      ((c j).subgroupOf θ.range).index) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) ?_
    (tendsto_upper_of_tendsto_atTop hθ b hc hβ)
  filter_upwards [hβ.eventually_ge_atTop i] with j hj
  rw [log_card_lowerApproximant_div_index hθ b hc hj,
    log_card_periodicPoints_finiteType_div_index hθ b hc j,
    ← log_card_fixedGridPolynomials_div_index S (S.N (j + 2) ⊓ S.K (β j))
      (inf_le_left.trans (Lueck.Setting.N_le_H (Nat.le_add_left 2 j)))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Real.log_le_log (Nat.cast_pos.mpr (natCard_fixedGridPolynomials_pos _)) ?_
  exact_mod_cast natCard_fixedGridPolynomials_mono
    (inf_le_inf_left _ (Lueck.Setting.K_antitone hj))

theorem shift_mem_lowerApproximant (i j : ℕ) (l₀ : θ.range) {y : θ.range → B}
    (hy : y ∈ lowerApproximant (β := β) hθ b i j) :
    (fun l => y (l₀ * l)) ∈ lowerApproximant (β := β) hθ b i j := by
  unfold lowerApproximant at hy ⊢
  split_ifs with h
  · rw [ite_eq_left h] at hy
    exact shift_mem_transport (fun g₀ f hf => shift_mem_fixedGridPolynomials hf g₀) l₀ hy
  · rw [ite_eq_right h] at hy
    have hy0 : y = 0 := (AddSubgroup.mem_bot).mp hy
    subst hy0
    exact (AddSubgroup.mem_bot).mpr rfl

include hc in
theorem periodic_of_mem_lowerApproximant (i j : ℕ) {y : θ.range → B}
    (hy : y ∈ lowerApproximant (β := β) hθ b i j) (m : θ.range) (hm : (m : G) ∈ c j)
    (l : θ.range) : y (m * l) = y l := by
  unfold lowerApproximant at hy
  split_ifs at hy with h
  · have hper : y ∈ periodicPoints θ.range (c j)
        (transport θ.range (MonoidHom.ofInjective hθ) b
          (fixedGridPolynomials S (S.N (j + 2) ⊓ S.K i)).toAddSubgroup : Set (θ.range → B)) := by
      rw [mem_periodicPoints_transport_iff, comap_ofInjective_eq, hc]
      refine ⟨hy, fun n hn g => ?_⟩
      exact hy.2 n ⟨hn.1, Lueck.Setting.K_antitone h hn.2⟩ g
    exact hper.2 m hm l
  · have hy0 : y = 0 := (AddSubgroup.mem_bot).mp hy
    subst hy0
    rfl

theorem image_restrict_lowerApproximant_eventually {i : ℕ} (hβ : ∀ᶠ j in atTop, i ≤ β j)
    (F : Finset θ.range) :
    ∀ᶠ j in atTop,
      (fun y : θ.range → B => fun f : F => y f) '' (lowerApproximant (β := β) hθ b i j : Set _) =
        (fun y : θ.range → B => fun f : F => y f) ''
          (transport θ.range (MonoidHom.ofInjective hθ) b (limitSubspace S i) : Set _) := by
  classical
  filter_upwards [hβ, eventually_image_restrict_eq (S := S) i
    (F.image (MonoidHom.ofInjective hθ).symm)] with j hj hj'
  unfold lowerApproximant
  rw [ite_eq_left hj]
  exact image_restrict_transport_eq F hj'

end Chain

end B0175
