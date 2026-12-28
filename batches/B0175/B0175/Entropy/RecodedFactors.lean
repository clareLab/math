module

public import B0175.Entropy.Recoding
public import B0175.Entropy.Closed
public import B0175.Entropy.GridSubshift
public import B0175.Chains.FreeSubgroup

@[expose] public section

namespace B0175

open Filter Topology

variable (S : Lueck.Setting)

def gridPattern : AddSubgroup (gridWindow S → S.F) where
  carrier := {ψ | (fun t => ψ ⟨S.u₁ t, u₁_mem_gridWindow S t⟩) ∈ Lueck.degreeAtMost S.F S.d ∧
    (fun t => ψ ⟨S.u₂ t, u₂_mem_gridWindow S t⟩) ∈ Lueck.degreeAtMost S.F S.d}
  add_mem' h h' := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  neg_mem' h := ⟨neg_mem h.1, neg_mem h.2⟩

theorem windowSubgroup_gridPattern :
    windowSubgroup (gridWindow S) (gridPattern S) = (gridPolynomials S).toAddSubgroup := by
  ext f
  exact Iff.rfl

theorem log_card_fixedGridPolynomials_div_relIndex (N : Subgroup S.G) [N.Normal]
    [N.FiniteIndex] :
    Real.log (Nat.card (fixedGridPolynomials S N)) / N.relIndex S.H = Real.log S.q * S.ν N := by
  rw [natCard_fixedGridPolynomials, Nat.cast_pow, Real.log_pow, Lueck.Setting.ν]
  ring

theorem natCard_transport_eq {G P V B : Type*} [Group G] [Group P] [AddCommGroup V]
    [AddCommGroup B] {L : Subgroup G} (e : P ≃* L) (b : B ≃+ V) (Y : AddSubgroup (P → V)) :
    Nat.card (transport L e b Y) = Nat.card Y :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ (transportMap_bijective L e b))
    fun _ => Iff.rfl)

theorem comap_range_subtype_ofInjective {P G : Type*} [Group P] [Group G] {φ : P →* G}
    (hφ : Function.Injective φ) (N : Subgroup G) :
    N.comap (φ.range.subtype.comp (MonoidHom.ofInjective hφ).toMonoidHom) = N.comap φ := by
  ext g
  simp [MonoidHom.ofInjective_apply]

section Chain

variable {S} {G : Type*} [Group G] {φ : S.H →* G} (hφ : Function.Injective φ)
  {B : Type*} [AddCommGroup B] (b : B ≃+ (rightTransversal S → S.F))

noncomputable abbrev recodedGridWindow : Finset φ.range :=
  recodedWindow (isComplement_rightTransversal S) φ.range (MonoidHom.ofInjective hφ)
    (gridWindow S)

noncomputable abbrev recodedGridPattern : AddSubgroup (recodedGridWindow hφ → B) :=
  recodedPattern (isComplement_rightTransversal S) φ.range (MonoidHom.ofInjective hφ) b
    (gridWindow S) (gridPattern S)

noncomputable def recodedLimitFactor (i : ℕ) : AddSubgroup (φ.range → B) :=
  transport φ.range (MonoidHom.ofInjective hφ) b
    (recodedSubgroup (isComplement_rightTransversal S) (limitSubspace S i))

theorem shift_mem_recodedLimitFactor (i : ℕ) (l₀ : φ.range) {y : φ.range → B}
    (hy : y ∈ recodedLimitFactor hφ b i) :
    (fun l => y (l₀ * l)) ∈ recodedLimitFactor hφ b i := by
  unfold recodedLimitFactor at hy ⊢
  exact shift_mem_transport (fun g₀ _ hf => shift_mem_recodedSubgroup
    (isComplement_rightTransversal S) (fun g₁ _ hf' => shift_mem_limitSubspace _ hf' g₁) g₀ hf)
    l₀ hy

theorem recodedLimitFactor_subset_finiteTypeSubshift (i : ℕ) :
    (recodedLimitFactor hφ b i : Set (φ.range → B)) ⊆
      finiteTypeSubshift φ.range (recodedGridWindow hφ) (recodedGridPattern hφ b) := by
  intro y hy
  rw [finiteTypeSubshift_recodedPattern, windowSubgroup_gridPattern, SetLike.mem_coe,
    mem_transport, mem_recodedSubgroup]
  rw [SetLike.mem_coe, recodedLimitFactor, mem_transport, mem_recodedSubgroup] at hy
  exact limitSubspace_le_gridPolynomials _ hy

theorem isClosed_recodedLimitFactor [TopologicalSpace B] [DiscreteTopology B] (i : ℕ) :
    IsClosed (recodedLimitFactor hφ b i : Set (φ.range → B)) := by
  classical
  set hT := isComplement_rightTransversal S
  set e := MonoidHom.ofInjective hφ
  convert isClosed_approximable {y' : φ.range → B | ∃ m,
    recoding hT (transportMap φ.range e b y') ∈ fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i)}
      using 1
  ext y
  constructor
  · intro hy W'
    rw [SetLike.mem_coe, recodedLimitFactor, mem_transport, mem_recodedSubgroup] at hy
    obtain ⟨m, f', hf', hff⟩ := hy (productWindow (rightTransversal S) (W'.image e.symm))
    obtain ⟨y', hy'⟩ := (transportMap_bijective φ.range e b).2 ((recoding hT).symm f')
    refine ⟨y', ⟨m, ?_⟩, fun w hw => ?_⟩
    · rw [hy', AddEquiv.apply_symm_apply]
      exact hf'
    · have h1 : transportMap φ.range e b y' (e.symm w) =
          transportMap φ.range e b y (e.symm w) := by
        rw [hy']
        funext t
        rw [recoding_symm_apply, ← recoding_mul_of_mem hT (transportMap φ.range e b y)]
        exact hff _ (mul_mem_productWindow (Finset.mem_image_of_mem _ hw) t)
      simp only [transportMap_apply, MulEquiv.apply_symm_apply] at h1
      exact b.injective h1
  · intro hy
    rw [SetLike.mem_coe, recodedLimitFactor, mem_transport, mem_recodedSubgroup]
    intro W
    obtain ⟨y', ⟨m, hm⟩, hyy⟩ := hy ((W.image (cosetPart hT)).image e)
    refine ⟨m, recoding hT (transportMap φ.range e b y'), hm, fun w hw => ?_⟩
    rw [recoding_apply, recoding_apply, transportMap_apply, transportMap_apply,
      hyy _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hw))]

variable {c : ℕ → Subgroup G} {β : ℕ → ℕ}
  (hc : ∀ j, (c j).comap φ = (S.N (j + 2) ⊓ S.K (β j)).subgroupOf S.H)

include hφ hc in
theorem index_subgroupOf_range (j : ℕ) :
    ((c j).subgroupOf φ.range).index = (S.N (j + 2) ⊓ S.K (β j)).relIndex S.H := by
  rw [index_subgroupOf_eq_index_comap (e := MonoidHom.ofInjective hφ),
    comap_range_subtype_ofInjective, hc]
  rfl

include hc in
theorem natCard_periodicPoints_recodedGrid (j : ℕ) :
    Nat.card (periodicPoints φ.range (c j)
      (finiteTypeSubshift φ.range (recodedGridWindow hφ) (recodedGridPattern hφ b))) =
      Nat.card (fixedGridPolynomials S (S.N (j + 2) ⊓ S.K (β j))) := by
  rw [natCard_periodicPoints_recodedPattern, comap_range_subtype_ofInjective, hc,
    Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (inf_le_left.trans (Lueck.Setting.N_le_H (Nat.le_add_left 2 j))),
    windowSubgroup_gridPattern]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

include hc in
theorem log_card_periodicPoints_recodedGrid_div_index (j : ℕ) :
    Real.log (Nat.card (periodicPoints φ.range (c j)
      (finiteTypeSubshift φ.range (recodedGridWindow hφ) (recodedGridPattern hφ b)))) /
        ((c j).subgroupOf φ.range).index =
      Real.log S.q * S.ν (S.N (j + 2) ⊓ S.K (β j)) := by
  rw [natCard_periodicPoints_recodedGrid hφ b hc, index_subgroupOf_range hφ hc]
  exact log_card_fixedGridPolynomials_div_relIndex S _

open Classical in
noncomputable def recodedLowerApproximant (i j : ℕ) : AddSubgroup (φ.range → B) :=
  if i ≤ β j then transport φ.range (MonoidHom.ofInjective hφ) b
    (recodedSubgroup (isComplement_rightTransversal S)
      (fixedGridPolynomials S (S.N (j + 2) ⊓ S.K i)).toAddSubgroup) else ⊥

include hc in
theorem log_card_recodedLowerApproximant_div_index {i j : ℕ} (h : i ≤ β j) :
    Real.log (Nat.card (recodedLowerApproximant (β := β) hφ b i j)) /
      ((c j).subgroupOf φ.range).index =
      Real.log (Nat.card (fixedGridPolynomials S (S.N (j + 2) ⊓ S.K i))) /
        (S.N (j + 2) ⊓ S.K (β j)).relIndex S.H := by
  rw [index_subgroupOf_range hφ hc]
  unfold recodedLowerApproximant
  rw [ite_eq_left h, natCard_transport_eq, natCard_recodedSubgroup]
  rfl

include hc in
theorem tendsto_upper_recoded_of_eventually_eq {i : ℕ} (hβ : ∀ᶠ j in atTop, β j = i) {a : ℝ}
    (ha : Tendsto (fun m => S.ν (S.N (m + 2) ⊓ S.K i)) atTop (𝓝 a)) :
    Tendsto (fun j => Real.log (Nat.card (periodicPoints φ.range (c j)
      (finiteTypeSubshift φ.range (recodedGridWindow hφ) (recodedGridPattern hφ b)))) /
        ((c j).subgroupOf φ.range).index) atTop (𝓝 (Real.log S.q * a)) := by
  refine (ha.const_mul (Real.log S.q)).congr' ?_
  filter_upwards [hβ] with j hj
  rw [log_card_periodicPoints_recodedGrid_div_index hφ b hc j, hj]

include hc in
theorem tendsto_upper_recoded_of_tendsto_atTop (hβ : Tendsto β atTop atTop) :
    Tendsto (fun j => Real.log (Nat.card (periodicPoints φ.range (c j)
      (finiteTypeSubshift φ.range (recodedGridWindow hφ) (recodedGridPattern hφ b)))) /
        ((c j).subgroupOf φ.range).index) atTop (𝓝 0) := by
  have h := (tendsto_ν_inf_K_zero S hβ (m := fun j => j + 2)
    fun j => Nat.le_add_left 2 j).const_mul (Real.log S.q)
  rw [mul_zero] at h
  refine h.congr fun j => ?_
  rw [log_card_periodicPoints_recodedGrid_div_index hφ b hc j]

include hc in
theorem tendsto_lower_recoded_of_eventually_eq {i : ℕ} (hβ : ∀ᶠ j in atTop, β j = i) {a : ℝ}
    (ha : Tendsto (fun m => S.ν (S.N (m + 2) ⊓ S.K i)) atTop (𝓝 a)) :
    Tendsto (fun j => Real.log (Nat.card (recodedLowerApproximant (β := β) hφ b i j)) /
      ((c j).subgroupOf φ.range).index) atTop (𝓝 (Real.log S.q * a)) := by
  refine (ha.const_mul (Real.log S.q)).congr' ?_
  filter_upwards [hβ] with j hj
  rw [log_card_recodedLowerApproximant_div_index hφ b hc hj.ge, hj,
    log_card_fixedGridPolynomials_div_relIndex S]

include hc in
theorem tendsto_lower_recoded_of_tendsto_atTop (i : ℕ) (hβ : Tendsto β atTop atTop) :
    Tendsto (fun j => Real.log (Nat.card (recodedLowerApproximant (β := β) hφ b i j)) /
      ((c j).subgroupOf φ.range).index) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) ?_
    (tendsto_upper_recoded_of_tendsto_atTop hφ b hc hβ)
  filter_upwards [hβ.eventually_ge_atTop i] with j hj
  rw [log_card_recodedLowerApproximant_div_index hφ b hc hj,
    log_card_periodicPoints_recodedGrid_div_index hφ b hc j,
    ← log_card_fixedGridPolynomials_div_relIndex S (S.N (j + 2) ⊓ S.K (β j))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Real.log_le_log (Nat.cast_pos.mpr (natCard_fixedGridPolynomials_pos _)) ?_
  exact_mod_cast natCard_fixedGridPolynomials_mono
    (inf_le_inf_left _ (Lueck.Setting.K_antitone hj))

theorem shift_mem_recodedLowerApproximant (i j : ℕ) (l₀ : φ.range) {y : φ.range → B}
    (hy : y ∈ recodedLowerApproximant (β := β) hφ b i j) :
    (fun l => y (l₀ * l)) ∈ recodedLowerApproximant (β := β) hφ b i j := by
  unfold recodedLowerApproximant at hy ⊢
  split_ifs with h
  · rw [ite_eq_left h] at hy
    exact shift_mem_transport (fun g₀ _ hf => shift_mem_recodedSubgroup
      (isComplement_rightTransversal S) (fun g₁ _ hf' => (Submodule.mem_toAddSubgroup _).2
        (shift_mem_fixedGridPolynomials ((Submodule.mem_toAddSubgroup _).1 hf') g₁)) g₀ hf) l₀ hy
  · rw [ite_eq_right h] at hy
    have hy0 : y = 0 := (AddSubgroup.mem_bot).mp hy
    subst hy0
    exact (AddSubgroup.mem_bot).mpr rfl

include hc in
theorem periodic_of_mem_recodedLowerApproximant (i j : ℕ) {y : φ.range → B}
    (hy : y ∈ recodedLowerApproximant (β := β) hφ b i j) (m : φ.range) (hm : (m : G) ∈ c j)
    (l : φ.range) : y (m * l) = y l := by
  unfold recodedLowerApproximant at hy
  split_ifs at hy with h
  · rw [mem_transport, mem_recodedSubgroup, Submodule.mem_toAddSubgroup] at hy
    have hper : y ∈ periodicPoints φ.range (c j)
        (transport φ.range (MonoidHom.ofInjective hφ) b
          (recodedSubgroup (isComplement_rightTransversal S)
            (fixedGridPolynomials S (S.N (j + 2) ⊓ S.K i)).toAddSubgroup) :
              Set (φ.range → B)) := by
      rw [mem_periodicPoints_transport_iff, comap_range_subtype_ofInjective, hc]
      refine ⟨(mem_recodedSubgroup _).2 ((Submodule.mem_toAddSubgroup _).2 hy),
        (periodic_recoding_iff (isComplement_rightTransversal S) _ _).2 fun n hn g => ?_⟩
      obtain ⟨n', hn', rfl⟩ := hn
      rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hn'
      exact hy.2 _ ⟨hn'.1, Lueck.Setting.K_antitone h hn'.2⟩ g
    exact hper.2 m hm l
  · have hy0 : y = 0 := (AddSubgroup.mem_bot).mp hy
    subst hy0
    rfl

theorem image_restrict_recodedLowerApproximant_eventually {i : ℕ}
    (hβ : ∀ᶠ j in atTop, i ≤ β j) (F : Finset φ.range) :
    ∀ᶠ j in atTop,
      (fun y : φ.range → B => fun f : F => y f) ''
          (recodedLowerApproximant (β := β) hφ b i j : Set _) =
        (fun y : φ.range → B => fun f : F => y f) '' (recodedLimitFactor hφ b i : Set _) := by
  classical
  filter_upwards [hβ, eventually_image_restrict_eq (S := S) i
    (productWindow (rightTransversal S) (F.image (MonoidHom.ofInjective hφ).symm))]
    with j hj hj'
  unfold recodedLowerApproximant recodedLimitFactor
  rw [ite_eq_left hj]
  rw [← Submodule.coe_toAddSubgroup] at hj'
  exact image_restrict_transport_eq F
    (image_restrict_recodedSubgroup_eq (isComplement_rightTransversal S) _ hj')

end Chain

end B0175
