module

public import B0175.Statements.Main
public import Lueck.Theorem

@[expose] public section

namespace B0175

open B0080

open Filter Topology Lueck

def retraction : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0, 1]

theorem retraction_of_zero : retraction (FreeGroup.of 0) = FreeGroup.of 0 := by
  simp [retraction]

theorem retraction_of_one : retraction (FreeGroup.of 1) = 1 := by
  simp [retraction]

theorem retraction_comp_retraction : retraction.comp retraction = retraction :=
  FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [retraction]

theorem retraction_retraction (g : FreeGroup (Fin 2)) : retraction (retraction g) = retraction g :=
  DFunLike.congr_fun retraction_comp_retraction g

theorem retraction_mem_zpowers (g : FreeGroup (Fin 2)) :
    retraction g ∈ Subgroup.zpowers (FreeGroup.of 0) := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i => fin_cases i <;> simp [retraction]
  | inv_of i h => simpa using h
  | mul x y hx hy => simpa using mul_mem hx hy

variable (S : Lueck.Setting)

theorem two_le_rank : 2 ≤ (S.q - 1) ^ 2 := by
  have h2 := S.prime.out.two_le
  have hl := S.h_large
  have h5 : 5 ≤ S.h := by omega
  have hq : 25 ≤ S.q := by
    have := Nat.pow_le_pow_left h5 2
    simpa [Lueck.Setting.q] using this
  calc 2 ≤ S.q - 1 := by omega
    _ ≤ (S.q - 1) ^ 2 := le_self_pow (by omega) two_ne_zero

noncomputable def freeEmbedding : FreeGroup (Fin 2) →* S.G :=
  S.H.subtype.comp ((Classical.choice S.nonempty_mulEquiv_freeGroup).symm.toMonoidHom.comp
    (FreeGroup.map (Fin.castLE (two_le_rank S))))

theorem freeEmbedding_injective : Function.Injective (freeEmbedding S) := by
  simp only [freeEmbedding, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (Subgroup.subtype_injective _).comp
    ((MulEquiv.injective _).comp (FreeGroup.map_injective (Fin.castLE_injective _)))

theorem freeEmbedding_mem_H (g : FreeGroup (Fin 2)) : freeEmbedding S g ∈ S.H :=
  ((Classical.choice S.nonempty_mulEquiv_freeGroup).symm
    (FreeGroup.map (Fin.castLE (two_le_rank S)) g)).2

noncomputable def freeCongruence (j : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  (S.N (j + 2)).comap (freeEmbedding S)

noncomputable def freeChain (j : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  freeCongruence S j ⊓ (freeCongruence S j).comap retraction

instance freeCongruence_normal (j : ℕ) : (freeCongruence S j).Normal := by
  unfold freeCongruence
  infer_instance

instance freeChain_normal (j : ℕ) : (freeChain S j).Normal := by
  unfold freeChain
  infer_instance

theorem hasPowerIndex_freeChain (j : ℕ) : HasPowerIndex S.p (freeChain S j) := by
  have h : HasPowerIndex S.p (freeCongruence S j) :=
    (Setting.hasPowerIndex_N (S := S) (j + 2)).comap (freeEmbedding S)
  exact h.inf (h.comap retraction)

instance freeChain_finiteIndex (j : ℕ) : (freeChain S j).FiniteIndex :=
  (hasPowerIndex_freeChain S j).finiteIndex

theorem freeCongruence_antitone : Antitone (freeCongruence S) := fun _ _ h =>
  Subgroup.comap_mono (Setting.N_antitone (S := S) (Nat.add_le_add_right h 2))

theorem freeChain_antitone : Antitone (freeChain S) := fun _ _ h =>
  inf_le_inf (freeCongruence_antitone S h) (Subgroup.comap_mono (freeCongruence_antitone S h))

theorem iInf_freeChain : ⨅ j, freeChain S j = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => freeEmbedding_injective S ?_
  rw [map_one]
  have hmem : freeEmbedding S g ∈ ⨅ m, (Setting.congruenceSubgroups S).term m :=
    Subgroup.mem_iInf.2 fun m =>
      Setting.N_antitone (S := S) (Nat.le_add_right m 2) (Subgroup.mem_iInf.1 hg m).1
  rw [(Setting.congruenceSubgroups S).iInf_eq_bot] at hmem
  exact Subgroup.mem_bot.1 hmem

theorem isResidualChain_freeChain : IsResidualChain (freeChain S) :=
  ⟨fun j => freeChain_normal S j, fun j => freeChain_finiteIndex S j, freeChain_antitone S,
    iInf_freeChain S⟩

theorem retraction_mem_freeChain {j : ℕ} {g : FreeGroup (Fin 2)} (hg : g ∈ freeChain S j) :
    retraction g ∈ freeChain S j :=
  ⟨hg.2, Subgroup.mem_comap.2 (by rw [retraction_retraction]; exact hg.2)⟩

theorem eq_retraction_of_forall {g : FreeGroup (Fin 2)}
    (hg : ∀ j, ∃ a : ℤ, ∃ e ∈ freeChain S j, g = FreeGroup.of 0 ^ a * e) :
    g = retraction g := by
  have key : ∀ j, g * (retraction g)⁻¹ ∈ freeChain S j := by
    intro j
    obtain ⟨a, e, he, rfl⟩ := hg j
    have hr : retraction (FreeGroup.of 0 ^ a * e) = FreeGroup.of 0 ^ a * retraction e := by
      rw [map_mul, map_zpow, retraction_of_zero]
    rw [hr, show FreeGroup.of 0 ^ a * e * (FreeGroup.of 0 ^ a * retraction e)⁻¹ =
        FreeGroup.of 0 ^ a * (e * (retraction e)⁻¹) * (FreeGroup.of 0 ^ a)⁻¹ by group]
    exact (freeChain_normal S j).conj_mem _
      (mul_mem he (inv_mem (retraction_mem_freeChain S he))) _
  have hmem : g * (retraction g)⁻¹ ∈ ⨅ j, freeChain S j := Subgroup.mem_iInf.2 key
  rw [iInf_freeChain] at hmem
  exact mul_inv_eq_one.1 (Subgroup.mem_bot.1 hmem)

theorem mem_zpowers_of_forall {g : FreeGroup (Fin 2)}
    (hg : ∀ j, ∃ a : ℤ, ∃ e ∈ freeChain S j, g = FreeGroup.of 0 ^ a * e) :
    g ∈ Subgroup.zpowers (FreeGroup.of 0) := by
  have h := eq_retraction_of_forall S hg
  rw [h]
  exact retraction_mem_zpowers g

section Depth

variable {E : Type*} [Group E]

def IsDepthFunction (c : ℕ → Subgroup E) (δ : E → ℕ∞) : Prop :=
  ∀ (i : ℕ) (s : E), (i : ℕ∞) ≤ δ s → ∃ j, ∀ t ∈ c j, (i : ℕ∞) ≤ δ (s * t)

open Classical in
noncomputable def chainDepth (c : ℕ → Subgroup E) (δ : E → ℕ∞) (j : ℕ) (s : E) : ℕ :=
  Nat.findGreatest (fun i : ℕ => ∀ t ∈ c j, (i : ℕ∞) ≤ δ (s * t)) j

variable (c : ℕ → Subgroup E) (δ : E → ℕ∞)

open Classical in
theorem chainDepth_spec (j : ℕ) (s : E) {t : E} (ht : t ∈ c j) :
    (chainDepth c δ j s : ℕ∞) ≤ δ (s * t) :=
  Nat.findGreatest_spec (P := fun i : ℕ => ∀ t ∈ c j, (i : ℕ∞) ≤ δ (s * t)) (Nat.zero_le j)
    (fun t _ => by simp) t ht

theorem chainDepth_le (j : ℕ) (s : E) : (chainDepth c δ j s : ℕ∞) ≤ δ s := by
  simpa using chainDepth_spec c δ j s (one_mem (c j))

open Classical in
theorem chainDepth_le_index (j : ℕ) (s : E) : chainDepth c δ j s ≤ j :=
  Nat.findGreatest_le j

open Classical in
theorem le_chainDepth {j i : ℕ} {s : E} (hij : i ≤ j) (h : ∀ t ∈ c j, (i : ℕ∞) ≤ δ (s * t)) :
    i ≤ chainDepth c δ j s :=
  Nat.le_findGreatest hij h

theorem chainDepth_mono (hc : Antitone c) (s : E) : Monotone fun j => chainDepth c δ j s :=
  fun j _ h => le_chainDepth c δ ((chainDepth_le_index c δ j s).trans h)
    fun _ ht => chainDepth_spec c δ j s (hc h ht)

theorem chainDepth_mul_of_mem {j : ℕ} (s : E) {t : E} (ht : t ∈ c j) :
    chainDepth c δ j (s * t) = chainDepth c δ j s := by
  apply le_antisymm
  · exact le_chainDepth c δ (chainDepth_le_index c δ j _) fun t' ht' => by
      simpa [mul_assoc] using chainDepth_spec c δ j (s * t) (mul_mem (inv_mem ht) ht')
  · exact le_chainDepth c δ (chainDepth_le_index c δ j _) fun t' ht' => by
      simpa [mul_assoc] using chainDepth_spec c δ j s (mul_mem ht ht')

theorem eventually_chainDepth_eq (hc : Antitone c) (hδ : IsDepthFunction c δ) {s : E} {i : ℕ}
    (hs : δ s = i) : ∀ᶠ j in atTop, chainDepth c δ j s = i := by
  obtain ⟨j₀, hj₀⟩ := hδ i s hs.ge
  filter_upwards [eventually_ge_atTop (max j₀ i)] with j hj
  apply le_antisymm
  · have h := chainDepth_le c δ j s
    rw [hs] at h
    exact_mod_cast h
  · exact le_chainDepth c δ (le_of_max_le_right hj) fun t ht =>
      hj₀ t (hc (le_of_max_le_left hj) ht)

theorem tendsto_chainDepth (hc : Antitone c) (hδ : IsDepthFunction c δ) {s : E} (hs : δ s = ⊤) :
    Tendsto (fun j => chainDepth c δ j s) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  obtain ⟨j₀, hj₀⟩ := hδ i s (by rw [hs]; exact le_top)
  filter_upwards [eventually_ge_atTop (max j₀ i)] with j hj
  exact le_chainDepth c δ (le_of_max_le_right hj) fun t ht => hj₀ t (hc (le_of_max_le_left hj) ht)

theorem eventually_notMem (hc : Antitone c) (hbot : ⨅ j, c j = ⊥) {g : E} (hg : g ≠ 1) :
    ∀ᶠ j in atTop, g ∉ c j := by
  have : ∃ m, g ∉ c m := by
    by_contra h
    push Not at h
    have hmem : g ∈ ⨅ j, c j := Subgroup.mem_iInf.2 h
    rw [hbot] at hmem
    exact hg (Subgroup.mem_bot.1 hmem)
  obtain ⟨m, hm⟩ := this
  filter_upwards [eventually_ge_atTop m] with j hj hgj
  exact hm (hc hj hgj)

theorem isDepthFunction_of_finite (hc : Antitone c) (hbot : ⨅ j, c j = ⊥)
    (hfin : ∀ i : ℕ, {s | δ s < (i : ℕ∞)}.Finite) : IsDepthFunction c δ := by
  intro i s hs
  have hev : ∀ᶠ j in atTop, ∀ a ∈ {s | δ s < (i : ℕ∞)}, s⁻¹ * a ∉ c j :=
    (eventually_all_finite (hfin i)).2 fun a ha => eventually_notMem c hc hbot (by
      intro h1
      rw [inv_mul_eq_one] at h1
      subst h1
      exact absurd hs (not_le.2 ha))
  obtain ⟨j, hj⟩ := hev.exists
  refine ⟨j, fun t ht => ?_⟩
  by_contra hlt
  exact hj (s * t) (not_le.1 hlt) (by simpa using ht)

end Depth

end B0175
