module

public import B0175.Chains.Semidirect
public import B0175.Chains.FreeGroupChain

@[expose] public section

namespace B0175

open B0080

open Filter Lueck

theorem map_inl_normal {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} (H : Subgroup N)
    [H.Normal] (hH : ∀ g, ∀ n ∈ H, φ g n ∈ H) :
    (H.map (SemidirectProduct.inl : N →* N ⋊[φ] G)).Normal := by
  constructor
  rintro _ ⟨h, hh, rfl⟩ g
  refine ⟨g.left * φ g.right h * g.left⁻¹, ‹H.Normal›.conj_mem _ (hH _ _ hh) _, ?_⟩
  conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  simp only [map_mul, map_inv, SemidirectProduct.inl_aut, mul_inv_rev]
  group

theorem hasPowerIndex_map_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} {p : ℕ}
    (H : Subgroup N) (hH : HasPowerIndex p H) (hG : ∃ e, Nat.card G = p ^ e) :
    HasPowerIndex p (H.map (SemidirectProduct.inl : N →* N ⋊[φ] G)) := by
  obtain ⟨a, ha⟩ := hH
  obtain ⟨b, hb⟩ := hG
  refine ⟨a + b, ?_⟩
  rw [Subgroup.index_map_of_injective H SemidirectProduct.inl_injective,
    SemidirectProduct.range_inl_eq_ker_rightHom, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective, Subgroup.card_top, ha, hb,
    pow_add]

variable (S : Lueck.Setting)

theorem crossProjection_crossEmbedding_u₁ {P : Type*} {x y x' y' : P} (h : x ≠ x') (t : S.F) :
    crossProjection S x' y' (crossEmbedding S x y (S.u₁ t)) = 1 := by
  simp [crossProjection, crossEmbedding, Setting.u₁, h]

theorem crossProjection_crossEmbedding_u₂ {P : Type*} {x y x' y' : P} (h : y ≠ y') (t : S.F) :
    crossProjection S x' y' (crossEmbedding S x y (S.u₂ t)) = 1 := by
  simp [crossProjection, crossEmbedding, Setting.u₂, h]

theorem crossProjection_comp_labelTranslation {P : Type*} [Group P] (c x y : P) :
    (crossProjection S x y).comp (labelTranslation S c) = crossProjection S (c⁻¹ * x) (c⁻¹ * y) :=
  Monoid.CoprodI.ext_hom _ _ fun i => MonoidHom.ext fun t => by
    obtain ⟨a, b⟩ := i
    have e1 : (c * a, b) = (x, false) ↔ (a, b) = (c⁻¹ * x, false) := by
      simp only [Prod.mk.injEq, eq_inv_mul_iff_mul_eq]
    have e2 : (c * a, b) = (y, true) ↔ (a, b) = (c⁻¹ * y, true) := by
      simp only [Prod.mk.injEq, eq_inv_mul_iff_mul_eq]
    simp only [crossProjection, MonoidHom.comp_apply, labelTranslation_of,
      Monoid.CoprodI.lift_of]
    by_cases h1 : (a, b) = (c⁻¹ * x, false)
    · rw [ite_eq_left (e1.2 h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 (e1.1 h)), ite_eq_right h1]
      by_cases h2 : (a, b) = (c⁻¹ * y, true)
      · rw [ite_eq_left (e2.2 h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 (e2.1 h)), ite_eq_right h2]

variable {P : Type*} [Group P] {K : Type*} [Field K] [Algebra S.F K]

noncomputable def depthSubgroup (ℓ : P × Bool → K) (m : ℕ) (b : P → ℕ) :
    Subgroup (Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F) :=
  lineSubgroup S ℓ m ⊓
    ⨅ xy : P × P, (S.K (b (xy.1⁻¹ * xy.2))).comap (crossProjection S xy.1 xy.2)

variable (ℓ : P × Bool → K) (m : ℕ) (b : P → ℕ)

theorem depthSubgroup_le : depthSubgroup S ℓ m b ≤ lineSubgroup S ℓ m := inf_le_left

instance depthSubgroup_normal : (depthSubgroup S ℓ m b).Normal := by
  have : (⨅ xy : P × P, (S.K (b (xy.1⁻¹ * xy.2))).comap (crossProjection S xy.1 xy.2)).Normal :=
    ⟨fun n hn g => Subgroup.mem_iInf.2 fun xy =>
      Subgroup.Normal.conj_mem _ (Subgroup.mem_iInf.1 hn xy) g⟩
  unfold depthSubgroup
  infer_instance

theorem hasPowerIndex_depthSubgroup [Finite P] [Finite K] :
    HasPowerIndex S.p (depthSubgroup S ℓ m b) := by
  have := Fintype.ofFinite P
  have : (⨅ xy : P × P, (S.K (b (xy.1⁻¹ * xy.2))).comap (crossProjection S xy.1 xy.2)).Normal :=
    ⟨fun n hn g => Subgroup.mem_iInf.2 fun xy =>
      Subgroup.Normal.conj_mem _ (Subgroup.mem_iInf.1 hn xy) g⟩
  exact (hasPowerIndex_lineSubgroup S ℓ m).inf
    (hasPowerIndex_iInf _ fun xy => (Setting.hasPowerIndex_K (S := S) _).comap _)

theorem labelTranslation_mem_depthSubgroup (c : P)
    {g : Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F}
    (hg : g ∈ depthSubgroup S ℓ m b) : labelTranslation S c g ∈ depthSubgroup S ℓ m b := by
  refine ⟨labelTranslation_mem_lineSubgroup S ℓ m c hg.1, Subgroup.mem_iInf.2 fun ⟨x, y⟩ => ?_⟩
  have h : crossProjection S (c⁻¹ * x) (c⁻¹ * y) g ∈ S.K (b ((c⁻¹ * x)⁻¹ * (c⁻¹ * y))) :=
    Subgroup.mem_iInf.1 hg.2 (c⁻¹ * x, c⁻¹ * y)
  have e : (c⁻¹ * x)⁻¹ * (c⁻¹ * y) = x⁻¹ * y := by group
  rw [e, ← crossProjection_comp_labelTranslation S c x y, MonoidHom.comp_apply] at h
  exact h

theorem comap_crossEmbedding_depthSubgroup (hℓ : Function.Injective ℓ) (hm : 2 ≤ m) (x y : P) :
    (depthSubgroup S ℓ m b).comap (crossEmbedding S x y) = S.N m ⊓ S.K (b (x⁻¹ * y)) := by
  rw [depthSubgroup, Subgroup.comap_inf, comap_crossEmbedding_lineSubgroup S ℓ m hℓ hm]
  apply le_antisymm
  · refine le_inf inf_le_left (inf_le_right.trans fun g hg => ?_)
    have h : crossProjection S x y (crossEmbedding S x y g) ∈ S.K (b (x⁻¹ * y)) :=
      Subgroup.mem_iInf.1 (Subgroup.mem_comap.1 hg) (x, y)
    have e := DFunLike.congr_fun (crossProjection_comp_crossEmbedding S x y) g
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at e
    rwa [e] at h
  · refine le_inf inf_le_left fun g hg => Subgroup.mem_comap.2
      (Subgroup.mem_iInf.2 fun ⟨x', y'⟩ => Subgroup.mem_comap.2 ?_)
    by_cases hx : x = x'
    · by_cases hy : y = y'
      · subst hx hy
        have e := DFunLike.congr_fun (crossProjection_comp_crossEmbedding S x y) g
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at e
        rw [e]
        exact hg.2
      · have h := H_le_ker_of_u₂ S ((crossProjection S x' y').comp (crossEmbedding S x y))
          (fun t => crossProjection_crossEmbedding_u₂ S (x := x) hy t)
          (Setting.N_le_H (S := S) hm hg.1)
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at h
        rw [h]
        exact one_mem _
    · have h := H_le_ker_of_u₁ S ((crossProjection S x' y').comp (crossEmbedding S x y))
        (fun t => crossProjection_crossEmbedding_u₁ S (y := y) hx t)
        (Setting.N_le_H (S := S) hm hg.1)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at h
      rw [h]
      exact one_mem _

noncomputable def wordMap {ι κ M : Type*} [Monoid M] (f : ι → κ)
    (w : Monoid.CoprodI.Word fun _ : ι => M) (hf : Set.InjOn f {i | ∃ x ∈ w.toList, x.1 = i}) :
    Monoid.CoprodI.Word fun _ : κ => M where
  toList := w.toList.map fun x => ⟨f x.1, x.2⟩
  ne_one l hl := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact w.ne_one x hx
  chain_ne := by
    rw [List.isChain_map]
    exact isChain_ne_comp f w.toList w.chain_ne hf

theorem wordMap_length {ι κ M : Type*} [Monoid M] (f : ι → κ)
    (w : Monoid.CoprodI.Word fun _ : ι => M) (hf : Set.InjOn f {i | ∃ x ∈ w.toList, x.1 = i}) :
    (wordMap f w hf).toList.length = w.toList.length := by
  simp [wordMap]

omit [Group P] in
theorem wordMap_prod {Q : Type*} (f : Q → P)
    (w : Monoid.CoprodI.Word fun _ : Q × Bool => Multiplicative S.F)
    (hf : Set.InjOn (fun i : Q × Bool => (f i.1, i.2)) {i | ∃ x ∈ w.toList, x.1 = i}) :
    (wordMap (fun i : Q × Bool => (f i.1, i.2)) w hf).prod = labelMap S f w.prod := by
  simp only [Monoid.CoprodI.Word.prod, wordMap, map_list_prod, List.map_map]
  congr 1

omit [Group P] in
theorem prod_mem_range_crossEmbedding {x y : P}
    (w : Monoid.CoprodI.Word fun _ : P × Bool => Multiplicative S.F)
    (hw : ∀ z ∈ w.toList, z.1 = (x, false) ∨ z.1 = (y, true)) :
    w.prod ∈ (crossEmbedding S x y).range := by
  have key : ∀ l : List (Σ _ : P × Bool, Multiplicative S.F),
      (∀ z ∈ l, z.1 = (x, false) ∨ z.1 = (y, true)) →
        (l.map fun l => Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F)
          (i := l.1) l.2).prod ∈ (crossEmbedding S x y).range := by
    intro l hl
    induction l with
    | nil => exact one_mem _
    | cons z l ih =>
      rw [List.map_cons, List.prod_cons]
      exact mul_mem (letterInclusion_mem_range S z.1 (hl z (by simp)) z.2)
        (ih fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
  exact key w.toList hw

theorem eventually_injOn {E : Type*} [Group E] (c : ℕ → Subgroup E) [∀ j, (c j).Normal]
    (hc : Antitone c) (hbot : ⨅ j, c j = ⊥) {A : Set E} (hA : A.Finite) :
    ∀ᶠ j in atTop, Set.InjOn (QuotientGroup.mk' (c j)) A := by
  have h : ∀ᶠ j in atTop, ∀ ab ∈ A ×ˢ A, ab.1 ≠ ab.2 → ab.1⁻¹ * ab.2 ∉ c j :=
    (eventually_all_finite (hA.prod hA)).2 fun ab _ => by
      by_cases hab : ab.1 = ab.2
      · exact Eventually.of_forall fun _ h => absurd hab h
      · exact (eventually_notMem c hc hbot fun h1 => hab (inv_mul_eq_one.1 h1)).mono
          fun _ hj _ => hj
  filter_upwards [h] with j hj a ha a' ha' e
  by_contra hne
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply] at e
  exact hj (a, a') ⟨ha, ha'⟩ hne (QuotientGroup.eq.1 e)

noncomputable def quotientDepth (δ : FreeGroup (Fin 2) → ℕ∞) (j : ℕ)
    (x : FreeGroup (Fin 2) ⧸ freeChain S j) : ℕ :=
  chainDepth (freeChain S) δ j x.out

theorem quotientDepth_mk (δ : FreeGroup (Fin 2) → ℕ∞) (j : ℕ) (s : FreeGroup (Fin 2)) :
    quotientDepth S δ j (s : FreeGroup (Fin 2) ⧸ freeChain S j) =
      chainDepth (freeChain S) δ j s := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (freeChain S j) s
  rw [quotientDepth, hh, chainDepth_mul_of_mem _ _ _ h.2]

noncomputable def levelSubgroup (δ : FreeGroup (Fin 2) → ℕ∞) (j : ℕ) :
    Subgroup (ExtendedGroup S) :=
  ((depthSubgroup S (lineLabel S (FreeGroup (Fin 2) ⧸ freeChain S j)) (j + 2)
    (quotientDepth S δ j)).map SemidirectProduct.inl).comap
      (quotientSemidirect S (QuotientGroup.mk' (freeChain S j)))

variable (δ : FreeGroup (Fin 2) → ℕ∞)

theorem map_inl_depthSubgroup_normal (j : ℕ) :
    ((depthSubgroup S (lineLabel S (FreeGroup (Fin 2) ⧸ freeChain S j)) (j + 2)
      (quotientDepth S δ j)).map (SemidirectProduct.inl :
        _ →* LabelledSemidirect S (FreeGroup (Fin 2) ⧸ freeChain S j))).Normal :=
  map_inl_normal _ fun c _ hn => labelTranslation_mem_depthSubgroup S _ _ _ c hn

instance levelSubgroup_normal (j : ℕ) : (levelSubgroup S δ j).Normal := by
  have := map_inl_depthSubgroup_normal S δ j
  unfold levelSubgroup
  infer_instance

theorem hasPowerIndex_levelSubgroup (j : ℕ) : HasPowerIndex S.p (levelSubgroup S δ j) := by
  have := map_inl_depthSubgroup_normal S δ j
  obtain ⟨e, he⟩ := hasPowerIndex_freeChain S j
  exact (hasPowerIndex_map_inl _ (hasPowerIndex_depthSubgroup S _ _ _)
    ⟨e, (Subgroup.index_eq_card _).symm.trans he⟩).comap _

theorem comap_positionEmbedding_levelSubgroup (j : ℕ) (s : FreeGroup (Fin 2)) :
    (levelSubgroup S δ j).comap (positionEmbedding S s) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) δ j s) := by
  have e : (quotientSemidirect S (QuotientGroup.mk' (freeChain S j))).comp
      (positionEmbedding S s) = SemidirectProduct.inl.comp
        (crossEmbedding S 1 (QuotientGroup.mk' (freeChain S j) s)) :=
    MonoidHom.ext fun g => quotientSemidirect_positionEmbedding S _ s g
  rw [levelSubgroup, Subgroup.comap_comap, e, ← Subgroup.comap_comap,
    Subgroup.comap_map_eq_self_of_injective SemidirectProduct.inl_injective,
    comap_crossEmbedding_depthSubgroup S _ _ _ (lineLabel_injective S _) (by omega), inv_one,
    one_mul, QuotientGroup.mk'_apply, quotientDepth_mk]

theorem snd_mem_of_mem_levelSubgroup {j : ℕ} {d : ExtendedGroup S}
    (hd : d ∈ levelSubgroup S δ j) : Monoid.Coprod.snd d ∈ freeChain S j := by
  obtain ⟨n, _, hn⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hd)
  have h := congrArg SemidirectProduct.rightHom hn
  rw [SemidirectProduct.rightHom_inl, rightHom_quotientSemidirect, QuotientGroup.mk'_apply]
    at h
  exact (QuotientGroup.eq_one_iff _).1 h.symm

theorem exists_mem_depthSubgroup_of_mem_levelSubgroup {j : ℕ} {d : ExtendedGroup S}
    (hd : d ∈ levelSubgroup S δ j) :
    ∃ n ∈ depthSubgroup S (lineLabel S (FreeGroup (Fin 2) ⧸ freeChain S j)) (j + 2)
      (quotientDepth S δ j),
      quotientSemidirect S (QuotientGroup.mk' (freeChain S j)) d = SemidirectProduct.inl n := by
  obtain ⟨n, hn, e⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hd)
  exact ⟨n, hn, e.symm⟩

noncomputable def depthChain (j : ℕ) : Subgroup (ExtendedGroup S) :=
  (S.N 2).comap (baseProjection S) ⊓ ⨅ i : Fin (j + 1), levelSubgroup S δ i

theorem iInf_levelSubgroup_normal (j : ℕ) : (⨅ i : Fin (j + 1), levelSubgroup S δ i).Normal :=
  ⟨fun _ hn g => Subgroup.mem_iInf.2 fun i =>
    Subgroup.Normal.conj_mem _ (Subgroup.mem_iInf.1 hn i) g⟩

instance depthChain_normal (j : ℕ) : (depthChain S δ j).Normal := by
  have := iInf_levelSubgroup_normal S δ j
  unfold depthChain
  infer_instance

theorem hasPowerIndex_depthChain (j : ℕ) : HasPowerIndex S.p (depthChain S δ j) := by
  have := iInf_levelSubgroup_normal S δ j
  exact ((Setting.hasPowerIndex_N (S := S) 2).comap _).inf
    (hasPowerIndex_iInf _ fun i => hasPowerIndex_levelSubgroup S δ i)

theorem depthChain_antitone : Antitone (depthChain S δ) := fun j j' h =>
  inf_le_inf_left _ (le_iInf fun i => iInf_le_of_le ⟨i, by have := i.2; omega⟩ le_rfl)

theorem mem_levelSubgroup_of_mem_depthChain {j : ℕ} {d : ExtendedGroup S}
    (hd : d ∈ depthChain S δ j) : d ∈ levelSubgroup S δ j :=
  Subgroup.mem_iInf.1 hd.2 ⟨j, Nat.lt_succ_self j⟩

theorem snd_mem_of_mem_depthChain {j : ℕ} {d : ExtendedGroup S}
    (hd : d ∈ depthChain S δ j) : Monoid.Coprod.snd d ∈ freeChain S j :=
  snd_mem_of_mem_levelSubgroup S δ (mem_levelSubgroup_of_mem_depthChain S δ hd)

theorem comap_positionEmbedding_depthChain (j : ℕ) (s : FreeGroup (Fin 2)) :
    (depthChain S δ j).comap (positionEmbedding S s) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) δ j s) := by
  rw [depthChain, Subgroup.comap_inf, Subgroup.comap_iInf, Subgroup.comap_comap,
    baseProjection_comp_positionEmbedding, Subgroup.comap_id]
  simp_rw [comap_positionEmbedding_levelSubgroup]
  apply le_antisymm
  · refine inf_le_right.trans ?_
    exact iInf_le (fun i : Fin (j + 1) =>
      S.N ((i : ℕ) + 2) ⊓ S.K (chainDepth (freeChain S) δ (i : ℕ) s)) ⟨j, Nat.lt_succ_self j⟩
  · refine le_inf (inf_le_left.trans (Setting.N_antitone (S := S) (by omega)))
      (le_iInf fun i => le_inf (inf_le_left.trans (Setting.N_antitone (S := S) ?_))
        (inf_le_right.trans (Setting.K_antitone (S := S)
          (chainDepth_mono _ δ (freeChain_antitone S) s ?_))))
    · have := i.2
      omega
    · have := i.2
      exact Nat.lt_succ_iff.1 this

theorem snd_eq_one_of_forall {d : ExtendedGroup S}
    (h : ∀ j, Monoid.Coprod.snd d ∈ freeChain S j) : Monoid.Coprod.snd d = 1 := by
  have hm : Monoid.Coprod.snd d ∈ ⨅ j, freeChain S j := Subgroup.mem_iInf.2 h
  rw [iInf_freeChain] at hm
  exact Subgroup.mem_bot.1 hm

theorem word_prod_equiv {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, DecidableEq (M i)] [DecidableEq ι] (z : Monoid.CoprodI M) :
    (Monoid.CoprodI.Word.equiv z).prod = z :=
  Monoid.CoprodI.Word.equiv.symm_apply_apply z

theorem word_toList_ne_nil {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, DecidableEq (M i)] [DecidableEq ι] {z : Monoid.CoprodI M} (hz : z ≠ 1) :
    (Monoid.CoprodI.Word.equiv z).toList ≠ [] := by
  intro h
  apply hz
  rw [← word_prod_equiv z, Monoid.CoprodI.Word.prod, h]
  rfl

theorem iInf_depthChain : ⨅ j, depthChain S δ j = ⊥ := by
  classical
  refine (Subgroup.eq_bot_iff_forall _).2 fun d hd => ?_
  have hd' : ∀ j, d ∈ depthChain S δ j := Subgroup.mem_iInf.1 hd
  have hsnd := snd_eq_one_of_forall S fun j => snd_mem_of_mem_depthChain S δ (hd' j)
  obtain ⟨z, hz⟩ := exists_inl_of_snd_eq_one S hsnd
  by_contra hd1
  have hz1 : z ≠ 1 := by
    rintro rfl
    apply hd1
    apply semidirectDecomposition_injective S
    rw [hz, map_one, map_one]
  set w := Monoid.CoprodI.Word.equiv z
  have hwz : w.prod = z := word_prod_equiv z
  have hw : w.toList ≠ [] := word_toList_ne_nil hz1
  let A : Set (FreeGroup (Fin 2)) :=
    (fun x : (Σ _ : FreeGroup (Fin 2) × Bool, Multiplicative S.F) => x.1.1) '' {x | x ∈ w.toList}
  have hA : A.Finite := (List.finite_toSet w.toList).image _
  obtain ⟨j, hinj, hlen⟩ := ((eventually_injOn (freeChain S) (freeChain_antitone S)
    (iInf_freeChain S) hA).and (eventually_ge_atTop w.toList.length)).exists
  have hf : Set.InjOn (fun i : FreeGroup (Fin 2) × Bool =>
      (QuotientGroup.mk' (freeChain S j) i.1, i.2)) {i | ∃ x ∈ w.toList, x.1 = i} := by
    rintro i ⟨x, hx, rfl⟩ i' ⟨x', hx', rfl⟩ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (hinj ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ e.1) e.2
  obtain ⟨n, hn, hdn⟩ := exists_mem_depthSubgroup_of_mem_levelSubgroup S δ
    (mem_levelSubgroup_of_mem_depthChain S δ (hd' j))
  rw [quotientSemidirect_eq_of_snd S _ hz] at hdn
  have hn' := SemidirectProduct.inl_injective hdn
  rw [← hwz, ← wordMap_prod S _ w hf] at hn'
  refine prod_notMem_lineSubgroup S _ (j + 2) (lineLabel_injective S _) (wordMap _ w hf) ?_ ?_
    (by rw [hn']; exact depthSubgroup_le S _ _ _ hn)
  · intro h
    have := congrArg List.length h
    rw [wordMap_length] at this
    exact hw (List.eq_nil_of_length_eq_zero this)
  · rw [wordMap_length]
    omega

theorem isResidualChain_depthChain : IsResidualChain (depthChain S δ) :=
  ⟨fun j => depthChain_normal S δ j, fun j => (hasPowerIndex_depthChain S δ j).finiteIndex,
    depthChain_antitone S δ, iInf_depthChain S δ⟩

def wordLabels {Q : Type*} (w : Monoid.CoprodI.Word fun _ : Q × Bool => Multiplicative S.F) :
    Set Q :=
  (fun x : (Σ _ : Q × Bool, Multiplicative S.F) => x.1.1) '' {x | x ∈ w.toList}

theorem wordLabels_finite {Q : Type*}
    (w : Monoid.CoprodI.Word fun _ : Q × Bool => Multiplicative S.F) : (wordLabels S w).Finite :=
  (List.finite_toSet w.toList).image _

theorem mem_wordLabels {Q : Type*}
    {w : Monoid.CoprodI.Word fun _ : Q × Bool => Multiplicative S.F}
    {x : Σ _ : Q × Bool, Multiplicative S.F} (hx : x ∈ w.toList) : x.1.1 ∈ wordLabels S w :=
  ⟨x, hx, rfl⟩

theorem notMem_range_crossEmbedding_of_notMem (s : FreeGroup (Fin 2)) {d : ExtendedGroup S}
    (hd : d ∉ (positionEmbedding S s).range)
    {z : Monoid.CoprodI fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F}
    (hz : semidirectDecomposition S d = SemidirectProduct.inl z) :
    z ∉ (crossEmbedding S 1 s).range := by
  rintro ⟨a, rfl⟩
  apply hd
  refine ⟨a, semidirectDecomposition_injective S ?_⟩
  rw [hz, ← MonoidHom.comp_apply (semidirectDecomposition S) (positionEmbedding S s),
    semidirectDecomposition_comp_positionEmbedding]
  exact MonoidHom.comp_apply _ _ _

theorem exists_letter_notMem_cross (s : FreeGroup (Fin 2))
    {z : Monoid.CoprodI fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F}
    (hz : z ∉ (crossEmbedding S 1 s).range)
    (w : Monoid.CoprodI.Word fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F)
    (hw : w.prod = z) : ∃ x ∈ w.toList, ¬(x.1 = (1, false) ∨ x.1 = (s, true)) := by
  by_contra hc
  have hm := prod_mem_range_crossEmbedding S (x := (1 : FreeGroup (Fin 2))) (y := s) w
    fun x hx => by_contra fun hx' => hc ⟨x, hx, hx'⟩
  rw [hw] at hm
  exact hz hm

theorem labelMap_prod_ne_crossEmbedding_mul (s : FreeGroup (Fin 2)) (j : ℕ)
    (w : Monoid.CoprodI.Word fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F)
    (x0 : Σ _ : FreeGroup (Fin 2) × Bool, Multiplicative S.F) (hx0 : x0 ∈ w.toList)
    (hf0 : ¬(x0.1 = (1, false) ∨ x0.1 = (s, true)))
    (hinj : Set.InjOn (QuotientGroup.mk' (freeChain S j)) (insert 1 (insert s (wordLabels S w))))
    (hlen : w.toList.length ≤ j) (a : S.G)
    {g : Monoid.CoprodI fun _ : (FreeGroup (Fin 2) ⧸ freeChain S j) × Bool => Multiplicative S.F}
    (hg : g ∈ lineSubgroup S (lineLabel S (FreeGroup (Fin 2) ⧸ freeChain S j)) (j + 2)) :
    labelMap S (QuotientGroup.mk' (freeChain S j)) w.prod ≠
      crossEmbedding S 1 (QuotientGroup.mk' (freeChain S j) s) a * g := by
  have hmemA : ∀ x ∈ w.toList, x.1.1 ∈ insert 1 (insert s (wordLabels S w)) := fun x hx =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (mem_wordLabels S hx))
  have hf : Set.InjOn (fun i : FreeGroup (Fin 2) × Bool =>
      (QuotientGroup.mk' (freeChain S j) i.1, i.2)) {i | ∃ x ∈ w.toList, x.1 = i} := by
    rintro i ⟨x, hx, rfl⟩ i' ⟨x', hx', rfl⟩ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (hinj (hmemA x hx) (hmemA x' hx') e.1) e.2
  have hf1 : ((QuotientGroup.mk' (freeChain S j) x0.1.1, x0.1.2) :
      (FreeGroup (Fin 2) ⧸ freeChain S j) × Bool) ≠ (1, false) := by
    intro e
    simp only [Prod.mk.injEq] at e
    apply hf0
    left
    refine Prod.ext (hinj (hmemA x0 hx0) (Set.mem_insert 1 _) ?_) e.2
    rw [e.1, map_one]
  have hf2 : ((QuotientGroup.mk' (freeChain S j) x0.1.1, x0.1.2) :
      (FreeGroup (Fin 2) ⧸ freeChain S j) × Bool) ≠
        (QuotientGroup.mk' (freeChain S j) s, true) := by
    intro e
    simp only [Prod.mk.injEq] at e
    apply hf0
    right
    exact Prod.ext (hinj (hmemA x0 hx0) (Set.mem_insert_of_mem _ (Set.mem_insert s _)) e.1) e.2
  have hmem : ∃ z ∈ (wordMap _ w hf).toList,
      z.1 = (QuotientGroup.mk' (freeChain S j) x0.1.1, x0.1.2) :=
    ⟨⟨(QuotientGroup.mk' (freeChain S j) x0.1.1, x0.1.2), x0.2⟩,
      List.mem_map.2 ⟨x0, hx0, rfl⟩, rfl⟩
  rw [← wordMap_prod S _ w hf]
  exact prod_ne_crossEmbedding_mul S _ (j + 2) (lineLabel_injective S _) 1 _ (wordMap _ w hf)
    (by rw [wordMap_length]; omega) _ hmem hf1 hf2 a hg

theorem snd_eq_one_of_forall_mem_mul (s : FreeGroup (Fin 2)) {d : ExtendedGroup S}
    (h : ∀ j, ∃ a r, r ∈ depthChain S δ j ∧ d = positionEmbedding S s a * r) :
    Monoid.Coprod.snd d = 1 := by
  refine snd_eq_one_of_forall S fun j => ?_
  obtain ⟨a, r, hr, hdr⟩ := h j
  rw [hdr, map_mul, snd_positionEmbedding, one_mul]
  exact snd_mem_of_mem_depthChain S δ hr

theorem labelMap_eq_crossEmbedding_mul (s : FreeGroup (Fin 2)) {d : ExtendedGroup S}
    {z : Monoid.CoprodI fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F}
    (hz : semidirectDecomposition S d = SemidirectProduct.inl z) {j : ℕ} {a : S.G}
    {r : ExtendedGroup S} (hr : r ∈ depthChain S δ j) (hdr : d = positionEmbedding S s a * r) :
    ∃ g ∈ lineSubgroup S (lineLabel S (FreeGroup (Fin 2) ⧸ freeChain S j)) (j + 2),
      labelMap S (QuotientGroup.mk' (freeChain S j)) z =
        crossEmbedding S 1 (QuotientGroup.mk' (freeChain S j) s) a * g := by
  obtain ⟨g, hg, hrg⟩ := exists_mem_depthSubgroup_of_mem_levelSubgroup S δ
    (mem_levelSubgroup_of_mem_depthChain S δ hr)
  refine ⟨g, depthSubgroup_le S _ _ _ hg, SemidirectProduct.inl_injective
    (φ := labelAction S (FreeGroup (Fin 2) ⧸ freeChain S j)) ?_⟩
  have hψ := congrArg (quotientSemidirect S (QuotientGroup.mk' (freeChain S j))) hdr
  rw [quotientSemidirect_eq_of_snd S _ hz, map_mul, quotientSemidirect_positionEmbedding, hrg]
    at hψ
  rw [hψ, map_mul]

theorem mem_range_of_forall_mem_mul (s : FreeGroup (Fin 2)) {d : ExtendedGroup S}
    (h : ∀ j, ∃ a r, r ∈ depthChain S δ j ∧ d = positionEmbedding S s a * r) :
    d ∈ (positionEmbedding S s).range := by
  classical
  by_contra hd
  obtain ⟨z, hz⟩ := exists_inl_of_snd_eq_one S (snd_eq_one_of_forall_mem_mul S δ s h)
  have hzr := notMem_range_crossEmbedding_of_notMem S s hd hz
  obtain ⟨x0, hx0, hf0⟩ := exists_letter_notMem_cross S s hzr (Monoid.CoprodI.Word.equiv z)
    (word_prod_equiv z)
  have hA : (insert 1 (insert s (wordLabels S (Monoid.CoprodI.Word.equiv z)))).Finite :=
    ((wordLabels_finite S _).insert s).insert 1
  obtain ⟨j, hinj, hlen⟩ := ((eventually_injOn (freeChain S) (freeChain_antitone S)
    (iInf_freeChain S) hA).and
      (eventually_ge_atTop (Monoid.CoprodI.Word.equiv z).toList.length)).exists
  obtain ⟨a, r, hr, hdr⟩ := h j
  obtain ⟨g, hg, hzg⟩ := labelMap_eq_crossEmbedding_mul S δ s hz hr hdr
  have hzg' := hzg
  rw [← word_prod_equiv z] at hzg'
  exact labelMap_prod_ne_crossEmbedding_mul S s j _ x0 hx0 hf0 hinj hlen a hg hzg'

theorem exists_depthChain (δ : FreeGroup (Fin 2) → ℕ∞) :
    ∃ R : ℕ → Subgroup (ExtendedGroup S), IsResidualChain R ∧
      (∀ j, HasPowerIndex S.p (R j)) ∧
      (∀ j s, (R j).comap (positionEmbedding S s) =
        S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) δ j s)) ∧
      (∀ j, R j ≤ (S.N 2).comap (baseProjection S)) ∧
      (∀ j, ∀ d ∈ R j, Monoid.Coprod.snd d ∈ freeChain S j) ∧
      ∀ s d, (∀ j, ∃ a r, r ∈ R j ∧ d = positionEmbedding S s a * r) →
        d ∈ (positionEmbedding S s).range :=
  ⟨depthChain S δ, isResidualChain_depthChain S δ, hasPowerIndex_depthChain S δ,
    comap_positionEmbedding_depthChain S δ, fun _ => inf_le_left,
    fun _ _ hd => snd_mem_of_mem_depthChain S δ hd,
    fun s _ h => mem_range_of_forall_mem_mul S δ s h⟩

end B0175
