module

public import B0175.Chains.SequenceChain
public import B0175.Chains.SequenceDepth
public import B0175.Chains.Automorphism
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

namespace B0175

open B0080

open Filter Lueck Pointwise

theorem exists_mul_of_mem_sup {G : Type*} [Group G] {H N : Subgroup G} [N.Normal] {g : G}
    (h : g ∈ H ⊔ N) : ∃ a ∈ H, ∃ r ∈ N, g = a * r := by
  have h2 : g ∈ (H : Set G) * (N : Set G) := by
    rw [← Subgroup.mul_normal]
    exact h
  obtain ⟨a, ha, r, hr, e⟩ := Set.mem_mul.1 h2
  exact ⟨a, ha, r, hr, e.symm⟩

theorem forall_mem_sup_of_not_eventually {G : Type*} [Group G] {c : ℕ → Subgroup G}
    (hc : Antitone c) {H : Subgroup G} {g : G} (h : ¬∀ᶠ j in atTop, g ∉ H ⊔ c j) (j : ℕ) :
    g ∈ H ⊔ c j := by
  rw [not_eventually] at h
  obtain ⟨j', hj', hmem⟩ := Filter.frequently_atTop.1 h j
  exact sup_le_sup_left (hc hj') _ (not_not.1 hmem)

theorem le_index_subgroupOf_zpowers {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    {g : G} {k : ℕ} (h : ∀ n ∈ Finset.Ioo 0 k, g ^ n ∉ H) :
    k ≤ (H.subgroupOf (Subgroup.zpowers g)).index := by
  let f : Fin k → Subgroup.zpowers g ⧸ H.subgroupOf (Subgroup.zpowers g) :=
    fun n => ((⟨g ^ (n : ℕ), Subgroup.npow_mem_zpowers g n⟩ : Subgroup.zpowers g) :
      Subgroup.zpowers g ⧸ H.subgroupOf (Subgroup.zpowers g))
  have hf : Function.Injective f := by
    intro a b hab
    have key : ∀ a b : Fin k, (a : ℕ) < b → f a ≠ f b := by
      intro a b hlt he
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at he
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at he
      have e : g ^ (b : ℕ) = g ^ (a : ℕ) * g ^ ((b : ℕ) - a) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [e, inv_mul_cancel_left] at he
      exact h ((b : ℕ) - a) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩) he
    rcases lt_trichotomy (a : ℕ) b with hlt | heq | hlt
    · exact absurd hab (key a b hlt)
    · exact Fin.ext heq
    · exact absurd hab.symm (key b a hlt)
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact this

variable (S : Lueck.Setting)

noncomputable def twistedChain (R : ℕ → Subgroup (ExtendedGroup S)) (m j : ℕ) :
    Subgroup (ExtendedGroup S) :=
  (sequenceChain S R j).comap (twist S ^ m).toMonoidHom

theorem twist_pow_comp_positionEmbedding (m : ℕ) (s : FreeGroup (Fin 2)) :
    (twist S ^ m).toMonoidHom.comp (positionEmbedding S s) =
      positionEmbedding S (s * FreeGroup.of 1 ^ m) :=
  MonoidHom.ext fun g => twist_pow_positionEmbedding S m s g

theorem comap_positionEmbedding_phaseKernel (s : FreeGroup (Fin 2)) (j : ℕ) :
    (phaseKernel S j).comap (positionEmbedding S s) = ⊤ := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_top, mem_phaseKernel,
    phaseHom_positionEmbedding, toAdd_one, Int.cast_zero]

variable {S} {R : ℕ → Subgroup (ExtendedGroup S)} {δ : FreeGroup (Fin 2) → ℕ∞}

theorem comap_positionEmbedding_twistedChain
    (hR : ∀ j s, (R j).comap (positionEmbedding S s) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) δ j s)) (m j : ℕ) (s : FreeGroup (Fin 2)) :
    (twistedChain S R m j).comap (positionEmbedding S s) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) δ j (s * FreeGroup.of 1 ^ m)) := by
  rw [twistedChain, Subgroup.comap_comap, twist_pow_comp_positionEmbedding, sequenceChain,
    Subgroup.comap_inf, hR, comap_positionEmbedding_phaseKernel, inf_top_eq]

theorem isResidualChain_twistedChain (hR : IsResidualChain R) (m : ℕ) :
    IsResidualChain (twistedChain S R m) :=
  isResidualChain_comap_mulEquiv (isResidualChain_sequenceChain S hR) (twist S ^ m)

theorem hasPowerIndex_twistedChain (hRn : ∀ j, (R j).Normal)
    (hRp : ∀ j, HasPowerIndex S.p (R j)) (m j : ℕ) :
    HasPowerIndex S.p (twistedChain S R m j) := by
  obtain ⟨e, he⟩ := hasPowerIndex_sequenceChain S hRn hRp j
  exact ⟨e, by rw [twistedChain, index_comap_mulEquiv, he]⟩

theorem mem_phaseKernel_of_mem_twistedChain {m j : ℕ} {d : ExtendedGroup S}
    (hd : d ∈ twistedChain S R m j) : d ∈ phaseKernel S j :=
  (twist_pow_mem_phaseKernel_iff S m j d).1 (Subgroup.mem_comap.1 hd).2

theorem eventually_notMem_cyclicPreimage_sup (hR : IsResidualChain R)
    (hsnd : ∀ j, ∀ d ∈ R j, Monoid.Coprod.snd d ∈ freeChain S j) (m : ℕ) {d : ExtendedGroup S}
    (hd : d ∉ cyclicPreimage S) :
    ∀ᶠ j in atTop, d ∉ cyclicPreimage S ⊔ twistedChain S R m j := by
  have hres := isResidualChain_twistedChain hR m
  by_contra h
  apply hd
  show Monoid.Coprod.snd d ∈ Subgroup.zpowers (FreeGroup.of 0)
  refine mem_zpowers_of_forall S fun j => ?_
  have := hres.1 j
  obtain ⟨a, ha, r, hr, rfl⟩ :=
    exists_mul_of_mem_sup (forall_mem_sup_of_not_eventually hres.2.2.1 h j)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (show Monoid.Coprod.snd a ∈ Subgroup.zpowers (FreeGroup.of 0) from ha)
  refine ⟨k, Monoid.Coprod.snd r, ?_, ?_⟩
  · have h1 := hsnd j ((twist S ^ m) r) (Subgroup.mem_comap.1 hr).1
    rwa [snd_twist_pow] at h1
  · rw [map_mul, ← hk]

theorem eventually_notMem_positionEmbedding_sup (hR : IsResidualChain R)
    (hmem : ∀ s d, (∀ j, ∃ a r, r ∈ R j ∧ d = positionEmbedding S s a * r) →
      d ∈ (positionEmbedding S s).range) (m : ℕ) (s : FreeGroup (Fin 2)) {d : ExtendedGroup S}
    (hd : d ∉ (positionEmbedding S s).range) :
    ∀ᶠ j in atTop, d ∉ (positionEmbedding S s).range ⊔ twistedChain S R m j := by
  have hres := isResidualChain_twistedChain hR m
  by_contra h
  apply hd
  have h1 : (twist S ^ m) d ∈ (positionEmbedding S (s * FreeGroup.of 1 ^ m)).range := by
    refine hmem _ _ fun j => ?_
    have := hres.1 j
    obtain ⟨x, hx, r, hr, e⟩ :=
      exists_mul_of_mem_sup (forall_mem_sup_of_not_eventually hres.2.2.1 h j)
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.1 hx
    refine ⟨a, (twist S ^ m) r, (Subgroup.mem_comap.1 hr).1, ?_⟩
    rw [e, map_mul, twist_pow_positionEmbedding]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 h1
  refine ⟨a, (twist S ^ m).injective ?_⟩
  rw [twist_pow_positionEmbedding, ha]

variable (S) in
theorem iInf_freeCongruence : ⨅ j, freeCongruence S j = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => freeEmbedding_injective S ?_
  rw [map_one]
  have hmem : freeEmbedding S g ∈ ⨅ m, (Setting.congruenceSubgroups S).term m :=
    Subgroup.mem_iInf.2 fun m =>
      Setting.N_antitone (S := S) (Nat.le_add_right m 2) (Subgroup.mem_iInf.1 hg m)
  rw [(Setting.congruenceSubgroups S).iInf_eq_bot] at hmem
  exact Subgroup.mem_bot.1 hmem

theorem eventually_pow_notMem_twistedChain
    (hR : ∀ j s, (R j).comap (positionEmbedding S s) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) δ j s)) (m k : ℕ) :
    ∀ᶠ j in atTop, ∀ n ∈ Finset.Ioo 0 k,
      baseInclusion S (freeEmbedding S (FreeGroup.of 0)) ^ n ∉ twistedChain S R m j := by
  rw [Filter.eventually_all_finset]
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Ioo.1 hn).1
  have hne : FreeGroup.of (0 : Fin 2) ^ n ≠ 1 := by
    intro h
    have h1 := congrArg FreeGroup.norm h
    rw [← zpow_natCast, FreeGroup.norm_of_zpow] at h1
    simp at h1
    omega
  filter_upwards [eventually_notMem (freeCongruence S) (freeCongruence_antitone S)
    (iInf_freeCongruence S) hne] with j hj hmem
  apply hj
  have e : baseInclusion S (freeEmbedding S (FreeGroup.of 0)) ^ n =
      positionEmbedding S 1 (freeEmbedding S (FreeGroup.of 0 ^ n)) := by
    rw [positionEmbedding_one, map_pow, map_pow]
  rw [e] at hmem
  have h2 : freeEmbedding S (FreeGroup.of 0 ^ n) ∈
      (twistedChain S R m j).comap (positionEmbedding S 1) := hmem
  rw [comap_positionEmbedding_twistedChain hR] at h2
  exact h2.1

variable (S) in
instance infinite_quotient_cyclicPreimage : Infinite (ExtendedGroup S ⧸ cyclicPreimage S) := by
  refine Infinite.of_injective (fun k : ℕ =>
    ((Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2) ^ (k : ℤ)) : ExtendedGroup S) :
      ExtendedGroup S ⧸ cyclicPreimage S)) fun k l h => ?_
  rw [QuotientGroup.eq] at h
  have h1 : Monoid.Coprod.snd ((Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2) ^ (k : ℤ)) :
      ExtendedGroup S)⁻¹ * Monoid.Coprod.inr (FreeGroup.of 1 ^ (l : ℤ))) ∈
        Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) := h
  rw [map_mul, map_inv, Monoid.Coprod.snd_apply_inr, Monoid.Coprod.snd_apply_inr] at h1
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 h1
  have h2 := congrArg (fun g => Multiplicative.toAdd (letterExponent 1 g)) ha
  simp [letterExponent] at h2
  omega

end B0175
