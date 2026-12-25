module

public import B0117.SliceBasis

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem exists_set_mem_notMem {a b : Fin d} (hab : a ≠ b) {s : ℕ} (hs1 : 1 ≤ s) (hsd : s < d) :
    ∃ I : Finset (Fin d), I.card = s ∧ a ∈ I ∧ b ∉ I := by
  have hU : ((univ.erase a).erase b).card = d - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, mem_univ b⟩), card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨J, hJU, hJc⟩ := exists_subset_card_eq (s := (univ.erase a).erase b) (n := s - 1)
    (by omega)
  have haJ : a ∉ J := fun h => by simpa using hJU h
  have hbJ : b ∉ J := fun h => by simpa using hJU h
  refine ⟨insert a J, ?_, mem_insert_self a J, ?_⟩
  · rw [card_insert_of_notMem haJ, hJc]; omega
  · simp only [mem_insert, not_or]; exact ⟨Ne.symm hab, hbJ⟩

theorem map_eq_of_forall_mem {I I' : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (hc : I.card = I'.card) (h : ∀ i ∈ I, g i ∈ I') : I.map g.toEmbedding = I' := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map, hc])
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  exact h y hy

theorem mem_iff_apply_mem_of_map_eq {I : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (h : I.map g.toEmbedding = I) (i : Fin d) : i ∈ I ↔ g i ∈ I := by
  have : g i ∈ I.map g.toEmbedding ↔ i ∈ I := by simp
  rw [h] at this
  exact this.symm

theorem exists_perm_map {I I' : Finset (Fin d)} (hc : I.card = I'.card) :
    ∃ g : Equiv.Perm (Fin d), I.map g.toEmbedding = I' := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq' (I.orderEmbOfFin rfl).injective
    (I'.orderEmbOfFin hc.symm).injective
  refine ⟨σ, map_eq_of_forall_mem hc fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := (mem_iff_orderEmbOfFin rfl i).1 hi
  rw [hσ]
  exact (mem_iff_orderEmbOfFin hc.symm _).2 ⟨j, rfl⟩

theorem swap_apply_mem {I : Finset (Fin d)} {x y z : Fin d} (hz : z ∈ I)
    (h : (x ∈ I ∧ y ∈ I) ∨ (x ∉ I ∧ y ∉ I)) : Equiv.swap x y z ∈ I := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rcases h with h | h
    · exact h.2
    · exact absurd (h1 ▸ hz) h.1
  · rcases h with h | h
    · exact h.1
    · exact absurd (h2 ▸ hz) h.2
  · exact hz

theorem exists_perm_fix_map {a : Fin d} {I I' : Finset (Fin d)} (hc : I.card = I'.card)
    (ha : a ∈ I) (ha' : a ∈ I') : ∃ g : Equiv.Perm (Fin d), g a = a ∧ I.map g.toEmbedding = I' := by
  obtain ⟨σ, hσ⟩ := exists_perm_map hc
  have hσa : σ a ∈ I' := by rw [← hσ]; exact mem_map_of_mem _ ha
  refine ⟨Equiv.swap (σ a) a * σ, by simp [Equiv.Perm.mul_apply],
    map_eq_of_forall_mem hc fun i hi => ?_⟩
  rw [Equiv.Perm.mul_apply]
  exact swap_apply_mem (by rw [← hσ]; exact mem_map_of_mem _ hi) (Or.inl ⟨hσa, ha'⟩)

theorem exists_perm_restrict {I : Finset (Fin d)} {u : Equiv.Perm (Fin d)}
    (hu : ∀ i, i ∈ I ↔ u i ∈ I) :
    ∃ u₁ : Equiv.Perm (Fin d), (∀ i ∈ I, u₁ i = u i) ∧ ∀ i ∉ I, u₁ i = i := by
  have hu' : ∀ i, i ∈ I ↔ u⁻¹ i ∈ I := fun i => by rw [hu (u⁻¹ i), perm_apply_inv]
  refine ⟨⟨fun i => if i ∈ I then u i else i, fun i => if i ∈ I then u⁻¹ i else i,
    fun i => ?_, fun i => ?_⟩, fun i hi => by simp [hi], fun i hi => by simp [hi]⟩
  · by_cases hi : i ∈ I
    · simp only [hi, (hu i).1 hi, ↓reduceIte, perm_inv_apply]
    · simp only [hi, ↓reduceIte]
  · by_cases hi : i ∈ I
    · simp only [hi, (hu' i).1 hi, ↓reduceIte, perm_apply_inv]
    · simp only [hi, ↓reduceIte]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem piecewise_piecewise_left (I : Finset (Fin d)) (x y y' : Fin d → V) :
    I.piecewise (I.piecewise x y) y' = I.piecewise x y' := by
  funext i
  by_cases hi : i ∈ I <;> simp [Finset.piecewise, hi]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem hasSymmetricBlock_perm {s : ℕ} {κ : Type} {r : κ → Term K V d}
    (hr : ∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock r J) (σ : Equiv.Perm (Fin d))
    (e : K → K) :
    ∀ J : Finset (Fin d), s < J.card →
      HasSymmetricBlock (fun k => ((r k).perm σ).withCoeff (e (r k).c)) J := by
  intro J hJ k hk
  obtain ⟨J₀, hJ₀, rfl⟩ := mem_image.1 hk
  have hc : s < J₀.card := by rwa [card_map] at hJ
  have := (hr J₀ hc k hJ₀).comp_perm σ
  show IsSymmetricOn (J₀.map σ.toEmbedding)
    (fun h => (r k).f ((J₀.map σ.toEmbedding).map σ.symm.toEmbedding) (h ∘ σ))
  rwa [Term.map_map_symm]

theorem upToRank_mul_comp {T : (Fin d → V) → K} (hTm : IsMultilinearOn univ T)
    {I : Finset (Fin d)} {F : (Fin d → V) → K} (hF : IsMultilinearOn Iᶜ F)
    (hFg : ∀ g : Equiv.Perm (Fin d), (∀ i ∈ I, g i = i) → ∀ y, F (y ∘ g) = F y)
    (y y' : Fin d → V) {g : Equiv.Perm (Fin d)} (hg : ∃ i ∈ I, g i ∉ I) :
    IsSymmetricUpToRank I
      (fun x => T (I.piecewise (I.piecewise x y ∘ g) y') * F (I.piecewise x y ∘ g)) 1 := by
  let A1 := I ∩ I.map g.toEmbedding
  let A2 := I ∩ (I.map g.toEmbedding)ᶜ
  have h1 : IsMultilinearOn A1 (fun x => T (I.piecewise (I.piecewise x y ∘ g) y')) := by
    have := hTm.slice I y'
    rw [inter_univ] at this
    exact (this.comp_perm g).slice I y
  have h2 : IsMultilinearOn A2 (fun x => F (I.piecewise x y ∘ g)) := by
    have := (hF.comp_perm g).slice I y
    rwa [map_compl_perm] at this
  have hA2 : A2.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have hsub : I ⊆ I.map g.toEmbedding := fun i hi => by
      by_contra hni
      have : i ∈ A2 := mem_inter.2 ⟨hi, mem_compl.2 hni⟩
      rw [hn] at this
      exact notMem_empty i this
    have heq : I.map g.toEmbedding = I :=
      (eq_of_subset_of_card_le hsub (by rw [card_map])).symm
    obtain ⟨i, hi, hgi⟩ := hg
    exact hgi (by rw [← heq]; exact mem_map_of_mem _ hi)
  have hdisj : Disjoint A1 A2 :=
    disjoint_left.2 fun i hi hi' => mem_compl.1 (mem_inter.1 hi').2 (mem_inter.1 hi).2
  have hunion : A1 ∪ A2 = I := by
    ext i; simp only [A1, A2, mem_union, mem_inter, mem_compl]; tauto
  by_cases hA1 : A1.Nonempty
  · exact IsSymmetricUpToRank.of_decompOn (decompOn_mul hA1 hA2 hdisj hunion h1 h2)
  · rw [not_nonempty_iff_eq_empty] at hA1
    have hA2I : A2 = I := by rw [← hunion, hA1, empty_union]
    have hconst : ∀ x, T (I.piecewise (I.piecewise x y ∘ g) y') =
        T (I.piecewise (I.piecewise 0 y ∘ g) y') := fun x =>
      h1.eq_of_eqOn _ _ fun i hi => by rw [hA1] at hi; exact absurd hi (notMem_empty i)
    have hgI : ∀ j ∈ I, g j ∉ I := fun j hj hgj => by
      have : g j ∈ A1 := mem_inter.2 ⟨hgj, mem_map_of_mem _ hj⟩
      rw [hA1] at this
      exact notMem_empty _ this
    refine (IsSymmetricUpToRank.of_symmetric (u := fun x =>
      T (I.piecewise (I.piecewise 0 y ∘ g) y') * F (I.piecewise x y ∘ g)) ?_ ?_).mono
      (Nat.zero_le 1) |>.congr fun x => by rw [hconst x]
    · have := h2.const_mul (T (I.piecewise (I.piecewise 0 y ∘ g) y'))
      rwa [hA2I] at this
    · intro v hv x
      show _ * F (I.piecewise (x ∘ v) y ∘ g) = _ * F (I.piecewise x y ∘ g)
      rw [piecewise_comp_perm v hv x y]
      have e : (I.piecewise x y ∘ v) ∘ g = (I.piecewise x y ∘ g) ∘ ⇑(g⁻¹ * v * g) :=
        comp_conj _ _ _
      rw [e, hFg _ (fun j hj => by simp [Equiv.Perm.mul_apply, hv _ (hgI j hj)])]

theorem mem_iff_apply_mem_map {I I' : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (h : I.map g.toEmbedding = I') (z : Fin d) : z ∈ I ↔ g z ∈ I' := by
  rw [← h, mem_map_equiv, Equiv.symm_apply_apply]

theorem exists_orbit_correction {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {T : (Fin d → V) → K} (hTm : IsMultilinearOn univ T) (hT : IsCocycleForm a b c T)
    {w s : ℕ} (hs1 : 1 ≤ s) (hsd : s < d) {ι : Type} [Fintype ι] {t : ι → Term K V d}
    (ht : IsExpansion Set.univ T w t)
    (hsym : ∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock t J) :
    ∃ B : (Fin d → V) → K, IsMultilinearOn univ B ∧
      (∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, B (h ∘ u) = B h) ∧
      DecompOn Set.univ univ B (2 ^ d * Fintype.card ι) ∧
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ ≤ Fintype.card ι + 2 * 2 ^ d * Fintype.card ι ^ 3 ∧
        IsExpansion Set.univ (fun h => T h - (B h - B (h ∘ Equiv.swap a b))) w t' ∧
        (∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock t' J) ∧
        ∀ I : Finset (Fin d), I.card = s →
          HasSliceProperty Set.univ I (fun h => T h - (B h - B (h ∘ Equiv.swap a b)))
            (2 * (3 * Fintype.card ι * Fintype.card ι + Fintype.card ι +
              2 * 2 ^ d * Fintype.card ι)) := by
  obtain ⟨I, hI, haI, hbI⟩ := exists_set_mem_notMem hab hs1 hsd
  obtain ⟨q, ys, bl, hq, hblm, hblg, hSP0, κ₀, _, r, hκ₀, hr, hrsym, hreval⟩ :=
    exists_slice_coordinates hab hac hbc hTm hT ht hsym hI haI hbI
  obtain ⟨hval, hsum⟩ := ht
  have hIne : I.Nonempty := ⟨a, haI⟩
  have hIc : Iᶜ.Nonempty := ⟨b, mem_compl.2 hbI⟩
  have hTI : ∀ y : Fin d → V, IsMultilinearOn I (fun h => T (I.piecewise h y)) := fun y => by
    have := hTm.slice I y
    rwa [inter_univ] at this
  let C : (Fin d → V) → K := fun x => ∑ l, T (I.piecewise x (ys l)) * bl l x
  have hCm : IsMultilinearOn univ C := by
    refine IsMultilinearOn.sum univ fun l _ => ?_
    have := (hTI (ys l)).mul_of_disjoint hIne hIc disjoint_compl_right (hblm l)
    rwa [union_compl] at this
  have hCdec : DecompOn Set.univ univ C q := by
    have := DecompOn.sum (W := Set.univ) univ fun l _ =>
      decompOn_mul hIne hIc disjoint_compl_right (union_compl I) (hTI (ys l)) (hblm l)
    rw [card_univ, Fintype.card_fin, mul_one] at this
    exact this
  have hblI : ∀ l (x y : Fin d → V), bl l (I.piecewise x y) = bl l y := fun l x y =>
    (hblm l).eq_of_eqOn _ _ fun i hi => by simp [Finset.piecewise, mem_compl.1 hi]
  have hCinv : ∀ u : Equiv.Perm (Fin d), u a = a → (∀ i, i ∈ I ↔ u i ∈ I) →
      ∀ z, C (z ∘ u) = C z := by
    intro u hua hu z
    obtain ⟨u₁, hu₁I, hu₁c⟩ := exists_perm_restrict hu
    have hu₂ : ∀ i ∈ I, (u₁⁻¹ * u) i = i := fun i hi => by
      rw [Equiv.Perm.mul_apply, ← hu₁I i hi, perm_inv_apply]
    have e : z ∘ ⇑u = (z ∘ ⇑u₁) ∘ ⇑(u₁⁻¹ * u) := by
      rw [← comp_perm_mul, mul_inv_cancel_left]
    have hC2 : ∀ w : Fin d → V, C (w ∘ ⇑(u₁⁻¹ * u)) = C w := by
      intro w
      refine Finset.sum_congr rfl fun l _ => ?_
      have : I.piecewise (w ∘ ⇑(u₁⁻¹ * u)) (ys l) = I.piecewise w (ys l) := by
        funext i
        by_cases hi : i ∈ I
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi, Finset.piecewise_eq_of_mem _ _ _ hi,
            comp_apply, hu₂ i hi]
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi]
      rw [this, hblg l _ hu₂]
    have hu₁a : u₁ a = a := by rw [hu₁I a haI, hua]
    have hu₁b : u₁ b = b := hu₁c b hbI
    rw [e, hC2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [piecewise_comp_perm u₁ hu₁c z (ys l), hT.1 u₁ hu₁a hu₁b]
    congr 1
    exact (hblm l).eq_of_eqOn _ _ fun i hi => by rw [comp_apply, hu₁c i (mem_compl.1 hi)]
  let 𝒮 := (univ : Finset (Finset (Fin d))).filter fun I' => I'.card = s ∧ a ∈ I'
  have h𝒮c : 𝒮.card ≤ 2 ^ d := by
    have := card_le_univ 𝒮
    rwa [Fintype.card_finset, Fintype.card_fin] at this
  have hπex : ∀ I' : Finset (Fin d), ∃ g : Equiv.Perm (Fin d),
      I' ∈ 𝒮 → g a = a ∧ I.map g.toEmbedding = I' := by
    intro I'
    by_cases hI' : I' ∈ 𝒮
    · obtain ⟨g, hg⟩ := exists_perm_fix_map (by rw [hI, (mem_filter.1 hI').2.1]) haI
        (mem_filter.1 hI').2.2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hI'⟩
  choose π hπ using hπex
  let B : (Fin d → V) → K := fun x => ∑ I' ∈ 𝒮, C (x ∘ π I')
  have hBm : IsMultilinearOn univ B := by
    refine IsMultilinearOn.sum 𝒮 fun I' _ => ?_
    have := hCm.comp_perm (π I')
    rwa [map_univ_perm] at this
  have hmem𝒮 : ∀ u : Equiv.Perm (Fin d), u a = a → ∀ I' ∈ 𝒮, I'.map u.toEmbedding ∈ 𝒮 := by
    intro u hu I' hI'
    obtain ⟨-, hc, ha⟩ := mem_filter.1 hI'
    have hus : u.symm a = a := by rw [Equiv.symm_apply_eq, hu]
    refine mem_filter.2 ⟨mem_univ _, by rw [card_map, hc], ?_⟩
    rw [mem_map_equiv, hus]; exact ha
  have hBinv : ∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, B (h ∘ u) = B h := by
    intro u hu x
    have hus : u.symm a = a := by rw [Equiv.symm_apply_eq, hu]
    show ∑ I' ∈ 𝒮, C ((x ∘ ⇑u) ∘ ⇑(π I')) = ∑ I' ∈ 𝒮, C (x ∘ ⇑(π I'))
    refine Finset.sum_nbij' (fun I' => I'.map u.toEmbedding)
      (fun I' => I'.map u.symm.toEmbedding) (hmem𝒮 u hu) (hmem𝒮 u.symm hus)
      (fun I' _ => Term.map_map_symm I' u) (fun I' _ => by
        have := Term.map_map_symm I' u.symm; rwa [Equiv.symm_symm] at this) ?_
    intro I' hI'
    have hI'' := hmem𝒮 u hu I' hI'
    obtain ⟨h1a, h1m⟩ := hπ I' hI'
    obtain ⟨h2a, h2m⟩ := hπ _ hI''
    set v := (π (I'.map u.toEmbedding))⁻¹ * u * π I' with hv
    have hva : v a = a := by
      rw [hv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1a, hu, Equiv.Perm.inv_eq_iff_eq,
        h2a]
    have hvI : ∀ i, i ∈ I ↔ v i ∈ I := by
      intro i
      have e1 : π (I'.map u.toEmbedding) (v i) = u (π I' i) := by
        rw [hv]; simp [Equiv.Perm.mul_apply]
      rw [mem_iff_apply_mem_map h1m i,
        mem_iff_apply_mem_map (rfl : I'.map u.toEmbedding = I'.map u.toEmbedding) (π I' i),
        ← e1, ← mem_iff_apply_mem_map h2m (v i)]
    have e : (x ∘ ⇑u) ∘ ⇑(π I') = (x ∘ ⇑(π (I'.map u.toEmbedding))) ∘ ⇑v := by
      rw [← comp_perm_mul, ← comp_perm_mul, hv]
      simp only [← mul_assoc, mul_inv_cancel, one_mul]
    rw [e, hCinv v hva hvI]
  have hBdec : DecompOn Set.univ univ B (2 ^ d * Fintype.card ι) := by
    have := DecompOn.sum (W := Set.univ) (B := univ) (N := q) 𝒮
      (F := fun I' h => C (h ∘ π I')) fun I' _ => by
        have h' := hCdec.perm (π I')
        rwa [map_univ_perm] at h'
    exact this.mono (Nat.mul_le_mul h𝒮c hq)
  let T' : (Fin d → V) → K := fun h => T h - (B h - B (h ∘ Equiv.swap a b))
  have hT'm : IsMultilinearOn univ T' := by
    refine hTm.sub (hBm.sub ?_)
    have := hBm.comp_perm (Equiv.swap a b)
    rwa [map_univ_perm] at this
  have hT' : IsCocycleForm a b c T' := hT.sub (isCocycleForm_of_invariant hab hac hbc hBinv)
  have hG2 : ∀ (g : Equiv.Perm (Fin d)) (y : Fin d → V), (∃ i ∈ I, g i ∉ I) →
      IsSymmetricUpToRank I (fun x => C (I.piecewise x y ∘ g)) q := by
    intro g y hg
    have := IsSymmetricUpToRank.sum univ fun l _ =>
      upToRank_mul_comp hTm (hblm l) (hblg l) y (ys l) hg
    rw [card_univ, Fintype.card_fin, mul_one] at this
    exact this
  have hI𝒮 : I ∈ 𝒮 := mem_filter.2 ⟨mem_univ _, hI, haI⟩
  have hproto : ∀ y, IsSymmetricUpToRank I (fun x => T' (I.piecewise x y))
      (3 * Fintype.card ι * Fintype.card ι + Fintype.card ι + 2 * 2 ^ d * Fintype.card ι) := by
    intro y
    have hmain := hSP0 y
    have hrest : IsSymmetricUpToRank I
        (fun x => ∑ I' ∈ 𝒮.erase I, C (I.piecewise x y ∘ π I')) ((𝒮.erase I).card * q) :=
      IsSymmetricUpToRank.sum _ fun I' hI' => by
        refine hG2 (π I') y ?_
        obtain ⟨hne, hI'm⟩ := mem_erase.1 hI'
        by_contra hn
        have hn' : ∀ i ∈ I, π I' i ∈ I := fun i hi => by_contra fun h => hn ⟨i, hi, h⟩
        exact hne ((hπ I' hI'm).2.symm.trans (map_eq_of_forall_mem rfl hn'))
    have htau : IsSymmetricUpToRank I
        (fun x => ∑ I' ∈ 𝒮, C (I.piecewise x y ∘ ⇑(Equiv.swap a b * π I'))) (𝒮.card * q) :=
      IsSymmetricUpToRank.sum _ fun I' hI' =>
        hG2 _ y ⟨a, haI, by simp [Equiv.Perm.mul_apply, (hπ I' hI').1, hbI]⟩
    refine (((hmain.sub hrest).add htau).congr fun x => ?_).mono ?_
    · have hsplit : B (I.piecewise x y) = C (I.piecewise x y ∘ π I) +
          ∑ I' ∈ 𝒮.erase I, C (I.piecewise x y ∘ π I') :=
        (Finset.add_sum_erase 𝒮 (fun I' => C (I.piecewise x y ∘ π I')) hI𝒮).symm
      have hmainC : C (I.piecewise x y ∘ π I) = ∑ l, bl l y * T (I.piecewise x (ys l)) := by
        rw [hCinv (π I) (hπ I hI𝒮).1 (mem_iff_apply_mem_of_map_eq (hπ I hI𝒮).2)]
        refine Finset.sum_congr rfl fun l _ => ?_
        show T (I.piecewise (I.piecewise x y) (ys l)) * bl l (I.piecewise x y) =
          bl l y * T (I.piecewise x (ys l))
        rw [piecewise_piecewise_left, hblI, mul_comm]
      have htauC : B (I.piecewise x y ∘ Equiv.swap a b) =
          ∑ I' ∈ 𝒮, C (I.piecewise x y ∘ ⇑(Equiv.swap a b * π I')) :=
        Finset.sum_congr rfl fun I' _ => by rw [comp_perm_mul]
      show _ = T (I.piecewise x y) - (B (I.piecewise x y) -
        B (I.piecewise x y ∘ Equiv.swap a b))
      rw [hsplit, hmainC, htauC]
      ring
    · have e1 : (𝒮.erase I).card * q ≤ 2 ^ d * Fintype.card ι :=
        Nat.mul_le_mul ((card_erase_le).trans h𝒮c) hq
      have e2 : 𝒮.card * q ≤ 2 ^ d * Fintype.card ι := Nat.mul_le_mul h𝒮c hq
      linarith
  set M0 := 3 * Fintype.card ι * Fintype.card ι + Fintype.card ι + 2 * 2 ^ d * Fintype.card ι
    with hM0
  have hcase1 : ∀ e : Equiv.Perm (Fin d), e a ∈ I → e b ∉ I → ∀ y,
      IsSymmetricUpToRank I (fun x => T' (I.piecewise x y ∘ e)) M0 := by
    intro e hea heb y
    let u := Equiv.swap (e b) b * Equiv.swap (e a) a
    have heab : e a ≠ e b := fun h => hab (e.injective h)
    have hua : u a = e a := by
      simp only [u, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact Equiv.swap_apply_of_ne_of_ne heab (fun h => hbI (h ▸ hea))
    have hub : u b = e b := by
      have h1 : Equiv.swap (e a) a b = b :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hbI (h ▸ hea)) (Ne.symm hab)
      simp only [u, Equiv.Perm.mul_apply, h1, Equiv.swap_apply_right]
    have huI : I.map u.toEmbedding = I := map_eq_of_forall_mem rfl fun i hi => by
      simp only [u, Equiv.Perm.mul_apply]
      exact swap_apply_mem (swap_apply_mem hi (Or.inl ⟨hea, haI⟩)) (Or.inr ⟨heb, hbI⟩)
    refine ((hproto (y ∘ u)).perm_of_map huI).congr fun x => ?_
    show T' (I.piecewise (x ∘ u) (y ∘ u)) = T' (I.piecewise x y ∘ e)
    rw [← piecewise_comp_of_map huI, hT'.comp_eq (g := u) (g' := e) hua hub]
  have hcase2 : ∀ e : Equiv.Perm (Fin d), e a ∉ I → e b ∈ I → ∀ y,
      IsSymmetricUpToRank I (fun x => T' (I.piecewise x y ∘ e)) M0 := by
    intro e hea heb y
    have h1 : (e * Equiv.swap a b) a ∈ I := by simpa [Equiv.Perm.mul_apply] using heb
    have h2 : (e * Equiv.swap a b) b ∉ I := by simpa [Equiv.Perm.mul_apply] using hea
    refine (hcase1 _ h1 h2 y).neg.congr fun x => ?_
    have := hT'.comp_add_comp_swap (g₁ := e) (g₂ := e * Equiv.swap a b)
      (by simp [Equiv.Perm.mul_apply]) (by simp [Equiv.Perm.mul_apply]) (I.piecewise x y)
    linear_combination -this
  have hpair : ∀ (e : Equiv.Perm (Fin d)) y,
      IsSymmetricUpToRank I (fun x => T' (I.piecewise x y ∘ e)) (2 * M0) := by
    intro e y
    by_cases hea : e a ∈ I <;> by_cases heb : e b ∈ I
    · obtain ⟨c', hc'⟩ := hIc
      have hc'I : c' ∉ I := mem_compl.1 hc'
      obtain ⟨g₁, hg₁a, hg₁b⟩ := exists_perm_pair hab (fun h : e a = c' => hc'I (h ▸ hea))
      obtain ⟨g₂, hg₂a, hg₂b⟩ := exists_perm_pair hab (fun h : c' = e b => hc'I (h ▸ heb))
      have h1 := hcase1 g₁ (by rw [hg₁a]; exact hea) (by rw [hg₁b]; exact hc'I) y
      have h2 := hcase2 g₂ (by rw [hg₂a]; exact hc'I) (by rw [hg₂b]; exact heb) y
      refine ((h1.add h2).congr fun x => ?_).mono (by omega)
      have hne' : g₂ b ≠ g₁ a := by
        rw [hg₂b, hg₁a]; exact fun h => hab (e.injective h.symm)
      exact hT'.comp_add_comp hab hac hbc (g₁ := g₁) (g₂ := g₂) (g₃ := e) hg₁a
        (by rw [hg₁b, hg₂a]) (by rw [hg₂b]) hne' _
    · exact (hcase1 e hea heb y).mono (by omega)
    · exact (hcase2 e hea heb y).mono (by omega)
    · refine (IsSymmetricUpToRank.of_symmetric ?_ ?_).mono (Nat.zero_le _)
      · have := (hT'm.comp_perm e).slice I y
        rwa [map_univ_perm, inter_univ] at this
      · intro v hv x
        show T' (I.piecewise (x ∘ v) y ∘ e) = T' (I.piecewise x y ∘ e)
        rw [piecewise_comp_perm v hv x y]
        have e1 : (I.piecewise x y ∘ v) ∘ e = (I.piecewise x y ∘ e) ∘ ⇑(e⁻¹ * v * e) :=
          comp_conj _ _ _
        rw [e1, hT'.1 _ (by simp [Equiv.Perm.mul_apply, hv _ hea])
          (by simp [Equiv.Perm.mul_apply, hv _ heb])]
  let tneg : {I' // I' ∈ 𝒮} × κ₀ → Term K V d := fun p =>
    ((r p.2).perm (π p.1.1)).withCoeff (-(r p.2).c)
  let tpos : {I' // I' ∈ 𝒮} × κ₀ → Term K V d := fun p =>
    ((r p.2).perm (Equiv.swap a b * π p.1.1)).withCoeff (id (r p.2).c)
  have hneg : ∀ (p : {I' // I' ∈ 𝒮} × κ₀) h, (tneg p).eval h = -(r p.2).eval (h ∘ π p.1.1) := by
    intro p h
    simp only [tneg, Term.eval_withCoeff]
    rw [← Term.eval_perm, Term.eval]
    simp only [Term.perm]; ring
  have hpos : ∀ (p : {I' // I' ∈ 𝒮} × κ₀) h,
      (tpos p).eval h = (r p.2).eval ((h ∘ Equiv.swap a b) ∘ π p.1.1) := by
    intro p h
    simp only [tpos, Term.eval_withCoeff, id]
    rw [← comp_perm_mul, ← Term.eval_perm, Term.eval]
    simp only [Term.perm]
  have hB' : ∀ z : Fin d → V, B z = ∑ p : {I' // I' ∈ 𝒮} × κ₀, (r p.2).eval (z ∘ π p.1.1) := by
    intro z
    rw [Fintype.sum_prod_type]
    show ∑ I' ∈ 𝒮, C (z ∘ π I') = _
    rw [← Finset.sum_coe_sort 𝒮]
    exact Finset.sum_congr rfl fun I' _ => hreval _
  refine ⟨B, hBm, hBinv, hBdec, ι ⊕ ({I' // I' ∈ 𝒮} × κ₀) ⊕ ({I' // I' ∈ 𝒮} × κ₀),
    inferInstance, Sum.elim t (Sum.elim tneg tpos), ?_, ⟨fun k => ?_, fun h _ => ?_⟩, ?_,
    fun I' hI' => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sum]
    have hν : Fintype.card ({I' // I' ∈ 𝒮} × κ₀) ≤ 2 ^ d * Fintype.card ι ^ 3 := by
      rw [Fintype.card_prod, Fintype.card_coe]
      calc 𝒮.card * Fintype.card κ₀ ≤ 2 ^ d * (q * Fintype.card ι * Fintype.card ι) :=
            Nat.mul_le_mul h𝒮c hκ₀
        _ ≤ 2 ^ d * (Fintype.card ι * Fintype.card ι * Fintype.card ι) := by gcongr
        _ = 2 ^ d * Fintype.card ι ^ 3 := by ring
    linarith
  · rcases k with k | p | p
    · exact hval k
    · obtain ⟨h1, h2, h3⟩ := hr p.2
      exact ⟨(h1.perm_univ _).withCoeff _,
        by simpa [tneg, Term.withCoeff, Term.card_perm] using h2,
        by simpa [tneg, Term.withCoeff, Term.weight_perm] using h3⟩
    · obtain ⟨h1, h2, h3⟩ := hr p.2
      exact ⟨(h1.perm_univ _).withCoeff _,
        by simpa [tpos, Term.withCoeff, Term.card_perm] using h2,
        by simpa [tpos, Term.withCoeff, Term.weight_perm] using h3⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hneg, hpos]
    rw [← hsum h fun _ => Set.mem_univ _]
    show T h - (B h - B (h ∘ Equiv.swap a b)) = _
    rw [hB' h, hB' (h ∘ Equiv.swap a b), Finset.sum_neg_distrib]
    ring
  · intro J hJ k hk
    rcases k with k | p | p
    · exact hsym J hJ k hk
    · exact hasSymmetricBlock_perm (κ := κ₀) hrsym (π p.1.1) (fun c => -c) J hJ p.2 hk
    · exact hasSymmetricBlock_perm (κ := κ₀) hrsym (Equiv.swap a b * π p.1.1) id J hJ p.2 hk
  · refine hasSliceProperty_of_upToRank fun y => ?_
    obtain ⟨g, hg⟩ := exists_perm_map (I := I) (I' := I') (by rw [hI, hI'])
    have h1 := (hpair g⁻¹ (y ∘ g)).perm g
    rw [hg] at h1
    refine h1.congr fun x => ?_
    show T' (I.piecewise (x ∘ g) (y ∘ g) ∘ ⇑g⁻¹) = T' (I'.piecewise x y)
    rw [← piecewise_comp_of_map hg]
    congr 1
    funext i
    exact congrArg (I'.piecewise x y) (perm_apply_inv g i)

end B0117
