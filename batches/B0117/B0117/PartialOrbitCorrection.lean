module

public import B0117.PartialSliceBasis

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def orbitFixing (S I : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  univ.filter fun I' => ∃ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) ∧
    I.map g.toEmbedding = I'

theorem mem_orbitFixing {S I I' : Finset (Fin d)} :
    I' ∈ orbitFixing S I ↔ ∃ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) ∧
      I.map g.toEmbedding = I' := by
  simp [orbitFixing]

theorem map_one_perm (J : Finset (Fin d)) : J.map (1 : Equiv.Perm (Fin d)).toEmbedding = J := by
  ext x
  rw [mem_map_equiv]
  exact Iff.rfl

theorem self_mem_orbitFixing (S I : Finset (Fin d)) : I ∈ orbitFixing S I :=
  mem_orbitFixing.2 ⟨1, fun _ _ => rfl, map_one_perm I⟩

theorem map_map_perm (I : Finset (Fin d)) (g u : Equiv.Perm (Fin d)) :
    (I.map g.toEmbedding).map u.toEmbedding = I.map (u * g).toEmbedding := by
  ext x
  simp only [mem_map_equiv]
  have : (u * g).symm x = g.symm (u.symm x) := by
    rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
  rw [this]

theorem map_mem_orbitFixing {S I I' : Finset (Fin d)} (hI' : I' ∈ orbitFixing S I)
    {u : Equiv.Perm (Fin d)} (hu : ∀ x, x ∉ S → u x = x) :
    I'.map u.toEmbedding ∈ orbitFixing S I := by
  obtain ⟨g, hg, rfl⟩ := mem_orbitFixing.1 hI'
  exact mem_orbitFixing.2 ⟨u * g, fix_mul hu hg, (map_map_perm I g u).symm⟩

theorem exists_perm_fix_map_of_mem {S I I' : Finset (Fin d)} {a : Fin d} (haS : a ∈ S)
    (haI : a ∈ I) (haI' : a ∈ I') (hI' : I' ∈ orbitFixing S I) :
    ∃ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) ∧ g a = a ∧ I.map g.toEmbedding = I' := by
  obtain ⟨g₀, hg₀, hm⟩ := mem_orbitFixing.1 hI'
  have hg₀a : g₀ a ∈ I' := by rw [← hm]; exact mem_map_of_mem _ haI
  refine ⟨Equiv.swap (g₀ a) a * g₀, fix_mul (fix_swap (perm_mem_of_fix hg₀ haS) haS) hg₀,
    by simp [Equiv.Perm.mul_apply], map_eq_of_forall_mem (by rw [← hm, card_map])
      fun i hi => ?_⟩
  rw [Equiv.Perm.mul_apply]
  exact swap_apply_mem (by rw [← hm]; exact mem_map_of_mem _ hi) (Or.inl ⟨hg₀a, haI'⟩)

omit [Field K] [AddCommGroup V] [Module K V] in
theorem hasPartiallySymmetricFactor_perm {S : Finset (Fin d)} {κ : Type} {r : κ → Term K V d}
    {σ : Equiv.Perm (Fin d)} (hσ : ∀ x, x ∉ S → σ x = x) (e : κ → K) {J : Finset (Fin d)}
    (hr : HasPartiallySymmetricFactor S r (J.map σ.symm.toEmbedding)) :
    HasPartiallySymmetricFactor S (fun k => ((r k).perm σ).withCoeff (e k)) J := by
  intro k hk
  obtain ⟨J₀, hJ₀, rfl⟩ := mem_image.1 hk
  have h0 : (J₀.map σ.toEmbedding).map σ.symm.toEmbedding = J₀ := Term.map_map_symm J₀ σ
  have hr' := hr k (by rw [h0]; exact hJ₀)
  rw [h0] at hr'
  have := hr'.comp_perm σ
  rw [inter_map_of_fix hσ] at this
  show IsSymmetricOn (J₀.map σ.toEmbedding ∩ S)
    (fun h => (r k).f ((J₀.map σ.toEmbedding).map σ.symm.toEmbedding) (h ∘ σ))
  rwa [h0]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem not_subset_of_mem_perm {S : Finset (Fin d)} {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ x, x ∉ S → σ x = x) {r : Term K V d} {c : K} (hr : ∀ B ∈ r.P, ¬S ⊆ B)
    {J : Finset (Fin d)} (hJ : J ∈ ((r.perm σ).withCoeff c).P) : ¬S ⊆ J := by
  have hJ' : J ∈ r.P.image fun B => B.map σ.toEmbedding := hJ
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hJ'
  intro hSJ
  refine hr B hB fun x hx => ?_
  have h1 := hSJ (perm_mem_of_fix hσ hx)
  rw [mem_map_equiv, Equiv.symm_apply_apply] at h1
  exact h1

theorem partiallySymmetricUpToRank_mul_comp {S : Finset (Fin d)} {T : (Fin d → V) → K}
    (hTm : IsMultilinearOn univ T) {I : Finset (Fin d)} {F : (Fin d → V) → K}
    (hF : IsMultilinearOn Iᶜ F)
    (hFg : ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → (∀ i ∈ I, g i = i) →
      ∀ y, F (y ∘ g) = F y)
    (y y' : Fin d → V) {g : Equiv.Perm (Fin d)} (hgS : ∀ x, x ∉ S → g x = x)
    (hg : ∃ i ∈ I, g i ∉ I) :
    IsPartiallySymmetricUpToRank S I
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
  · exact IsPartiallySymmetricUpToRank.of_decompOn (decompOn_mul hA1 hA2 hdisj hunion h1 h2)
  · rw [not_nonempty_iff_eq_empty] at hA1
    have hA2I : A2 = I := by rw [← hunion, hA1, empty_union]
    have hconst : ∀ x, T (I.piecewise (I.piecewise x y ∘ g) y') =
        T (I.piecewise (I.piecewise 0 y ∘ g) y') := fun x =>
      h1.eq_of_eqOn _ _ fun i hi => by rw [hA1] at hi; exact absurd hi (notMem_empty i)
    have hgI : ∀ j ∈ I, g j ∉ I := fun j hj hgj => by
      have : g j ∈ A1 := mem_inter.2 ⟨hgj, mem_map_of_mem _ hj⟩
      rw [hA1] at this
      exact notMem_empty _ this
    refine (IsPartiallySymmetricUpToRank.of_symmetric (u := fun x =>
      T (I.piecewise (I.piecewise 0 y ∘ g) y') * F (I.piecewise x y ∘ g)) ?_ ?_).mono
      (Nat.zero_le 1) |>.congr fun x => by rw [hconst x]
    · have := h2.const_mul (T (I.piecewise (I.piecewise 0 y ∘ g) y'))
      rwa [hA2I] at this
    · intro v hv x
      have hvS : ∀ i, i ∉ S → v i = i := fun i hi => hv i fun h => hi (mem_inter.1 h).2
      have hvI : ∀ i, i ∉ I → v i = i := fun i hi => hv i fun h => hi (mem_inter.1 h).1
      show _ * F (I.piecewise (x ∘ v) y ∘ g) = _ * F (I.piecewise x y ∘ g)
      rw [piecewise_comp_perm v hvI x y]
      have e : (I.piecewise x y ∘ v) ∘ g = (I.piecewise x y ∘ g) ∘ ⇑(g⁻¹ * v * g) :=
        comp_conj _ _ _
      rw [e, hFg _ (fix_mul (fix_mul (fix_inv hgS) hvS) hgS)
        (fun j hj => by simp [Equiv.Perm.mul_apply, hvI _ (hgI j hj)])]

theorem exists_partial_orbit_correction {S : Finset (Fin d)} {a b c : Fin d} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    {T : (Fin d → V) → K} (hTm : IsMultilinearOn univ T) (hT : IsPartialCocycleForm S a b c T)
    {w s : ℕ} {ι : Type} [Fintype ι] {t : ι → Term K V d} (ht : IsExpansion Set.univ T w t)
    (hsym : ∀ J : Finset (Fin d), s < J.card → HasPartiallySymmetricFactor S t J)
    (hno : ∀ k J, J ∈ (t k).P → ¬S ⊆ J)
    {I : Finset (Fin d)} (hI : I.card = s) (haI : a ∈ I) (hbI : b ∉ I) :
    ∃ B : (Fin d → V) → K, IsMultilinearOn univ B ∧
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → ∀ h, B (h ∘ u) = B h) ∧
      DecompOn Set.univ univ B (2 ^ d * Fintype.card ι) ∧
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ ≤ Fintype.card ι + 2 * 2 ^ d * Fintype.card ι ^ 3 ∧
        IsExpansion Set.univ (fun h => T h - (B h - B (h ∘ Equiv.swap a b))) w t' ∧
        (∀ J : Finset (Fin d), s < J.card → HasPartiallySymmetricFactor S t' J) ∧
        (∀ k J, J ∈ (t' k).P → ¬S ⊆ J) ∧
        (∀ J : Finset (Fin d), J.card = s → J ∉ orbitFixing S I →
          (∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) →
            HasPartiallySymmetricFactor S t (J.map g.toEmbedding)) →
          HasPartiallySymmetricFactor S t' J) ∧
        ∀ I' ∈ orbitFixing S I,
          HasPartialSliceProperty S Set.univ I' (fun h => T h - (B h - B (h ∘ Equiv.swap a b)))
            (2 * (3 * Fintype.card ι * Fintype.card ι + Fintype.card ι +
              2 * 2 ^ d * Fintype.card ι)) := by
  obtain ⟨q, ys, bl, hq, hblm, hblg, hSP0, κ₀, _, r, hκ₀, hr, hrsym, hrsub, hreval⟩ :=
    exists_partial_slice_coordinates hab hac hbc haS hbS hcS hTm hT ht hsym hI haI hbI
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
  have hCinv : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
      (∀ i, i ∈ I ↔ u i ∈ I) → ∀ z, C (z ∘ u) = C z := by
    intro u huS hua hu z
    obtain ⟨u₁, hu₁I, hu₁c⟩ := exists_perm_restrict hu
    have hu₁S : ∀ x, x ∉ S → u₁ x = x := fun x hx => by
      by_cases hxI : x ∈ I
      · rw [hu₁I x hxI, huS x hx]
      · exact hu₁c x hxI
    have hu₂ : ∀ i ∈ I, (u₁⁻¹ * u) i = i := fun i hi => by
      rw [Equiv.Perm.mul_apply, ← hu₁I i hi, perm_inv_apply]
    have hu₂S : ∀ x, x ∉ S → (u₁⁻¹ * u) x = x := fix_mul (fix_inv hu₁S) huS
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
      rw [this, hblg l _ hu₂S hu₂]
    have hu₁a : u₁ a = a := by rw [hu₁I a haI, hua]
    have hu₁b : u₁ b = b := hu₁c b hbI
    rw [e, hC2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [piecewise_comp_perm u₁ hu₁c z (ys l), hT.1 u₁ hu₁S hu₁a hu₁b]
    congr 1
    exact (hblm l).eq_of_eqOn _ _ fun i hi => by rw [comp_apply, hu₁c i (mem_compl.1 hi)]
  let 𝒮 := (orbitFixing S I).filter fun I' => a ∈ I'
  have h𝒮c : 𝒮.card ≤ 2 ^ d := by
    have := card_le_univ 𝒮
    rwa [Fintype.card_finset, Fintype.card_fin] at this
  have hπex : ∀ I' : Finset (Fin d), ∃ g : Equiv.Perm (Fin d),
      I' ∈ 𝒮 → (∀ x, x ∉ S → g x = x) ∧ g a = a ∧ I.map g.toEmbedding = I' := by
    intro I'
    by_cases hI' : I' ∈ 𝒮
    · obtain ⟨g, hg⟩ := exists_perm_fix_map_of_mem haS haI (mem_filter.1 hI').2
        (mem_filter.1 hI').1
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hI'⟩
  choose π hπ using hπex
  let B : (Fin d → V) → K := fun x => ∑ I' ∈ 𝒮, C (x ∘ π I')
  have hBm : IsMultilinearOn univ B := by
    refine IsMultilinearOn.sum 𝒮 fun I' _ => ?_
    have := hCm.comp_perm (π I')
    rwa [map_univ_perm] at this
  have hmem𝒮 : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
      ∀ I' ∈ 𝒮, I'.map u.toEmbedding ∈ 𝒮 := by
    intro u huS hu I' hI'
    have hus : u.symm a = a := by rw [Equiv.symm_apply_eq, hu]
    refine mem_filter.2 ⟨map_mem_orbitFixing (mem_filter.1 hI').1 huS, ?_⟩
    rw [mem_map_equiv, hus]; exact (mem_filter.1 hI').2
  have hBinv : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
      ∀ h, B (h ∘ u) = B h := by
    intro u huS hu x
    have hus : u.symm a = a := by rw [Equiv.symm_apply_eq, hu]
    have husS : ∀ x, x ∉ S → u.symm x = x := fun x hx => by
      rw [Equiv.symm_apply_eq]; exact (huS x hx).symm
    show ∑ I' ∈ 𝒮, C ((x ∘ ⇑u) ∘ ⇑(π I')) = ∑ I' ∈ 𝒮, C (x ∘ ⇑(π I'))
    refine Finset.sum_nbij' (fun I' => I'.map u.toEmbedding)
      (fun I' => I'.map u.symm.toEmbedding) (hmem𝒮 u huS hu) (hmem𝒮 u.symm husS hus)
      (fun I' _ => Term.map_map_symm I' u) (fun I' _ => by
        have := Term.map_map_symm I' u.symm; rwa [Equiv.symm_symm] at this) ?_
    intro I' hI'
    have hI'' := hmem𝒮 u huS hu I' hI'
    obtain ⟨h1S, h1a, h1m⟩ := hπ I' hI'
    obtain ⟨h2S, h2a, h2m⟩ := hπ _ hI''
    set v := (π (I'.map u.toEmbedding))⁻¹ * u * π I' with hv
    have hvS : ∀ x, x ∉ S → v x = x := fix_mul (fix_mul (fix_inv h2S) huS) h1S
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
    rw [e, hCinv v hvS hva hvI]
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
  have hT' : IsPartialCocycleForm S a b c T' :=
    hT.sub (isPartialCocycleForm_of_invariant hab hac hbc haS hbS hcS hBinv)
  have hG2 : ∀ (g : Equiv.Perm (Fin d)) (y : Fin d → V), (∀ x, x ∉ S → g x = x) →
      (∃ i ∈ I, g i ∉ I) →
      IsPartiallySymmetricUpToRank S I (fun x => C (I.piecewise x y ∘ g)) q := by
    intro g y hgS hg
    have := IsPartiallySymmetricUpToRank.sum univ fun l _ =>
      partiallySymmetricUpToRank_mul_comp hTm (hblm l) (hblg l) y (ys l) hgS hg
    rw [card_univ, Fintype.card_fin, mul_one] at this
    exact this
  have hI𝒮 : I ∈ 𝒮 := mem_filter.2 ⟨self_mem_orbitFixing S I, haI⟩
  have hproto : ∀ y, IsPartiallySymmetricUpToRank S I (fun x => T' (I.piecewise x y))
      (3 * Fintype.card ι * Fintype.card ι + Fintype.card ι + 2 * 2 ^ d * Fintype.card ι) := by
    intro y
    have hmain := hSP0 y
    have hrest : IsPartiallySymmetricUpToRank S I
        (fun x => ∑ I' ∈ 𝒮.erase I, C (I.piecewise x y ∘ π I')) ((𝒮.erase I).card * q) :=
      IsPartiallySymmetricUpToRank.sum _ fun I' hI' => by
        obtain ⟨hne, hI'm⟩ := mem_erase.1 hI'
        refine hG2 (π I') y (hπ I' hI'm).1 ?_
        by_contra hn
        have hn' : ∀ i ∈ I, π I' i ∈ I := fun i hi => by_contra fun h => hn ⟨i, hi, h⟩
        exact hne ((hπ I' hI'm).2.2.symm.trans (map_eq_of_forall_mem rfl hn'))
    have htau : IsPartiallySymmetricUpToRank S I
        (fun x => ∑ I' ∈ 𝒮, C (I.piecewise x y ∘ ⇑(Equiv.swap a b * π I'))) (𝒮.card * q) :=
      IsPartiallySymmetricUpToRank.sum _ fun I' hI' =>
        hG2 _ y (fix_mul (fix_swap haS hbS) (hπ I' hI').1)
          ⟨a, haI, by simp [Equiv.Perm.mul_apply, (hπ I' hI').2.1, hbI]⟩
    refine (((hmain.sub hrest).add htau).congr fun x => ?_).mono ?_
    · have hsplit : B (I.piecewise x y) = C (I.piecewise x y ∘ π I) +
          ∑ I' ∈ 𝒮.erase I, C (I.piecewise x y ∘ π I') :=
        (Finset.add_sum_erase 𝒮 (fun I' => C (I.piecewise x y ∘ π I')) hI𝒮).symm
      have hmainC : C (I.piecewise x y ∘ π I) = ∑ l, bl l y * T (I.piecewise x (ys l)) := by
        rw [hCinv (π I) (hπ I hI𝒮).1 (hπ I hI𝒮).2.1
          (mem_iff_apply_mem_of_map_eq (hπ I hI𝒮).2.2)]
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
  have hcase1 : ∀ e : Equiv.Perm (Fin d), (∀ x, x ∉ S → e x = x) → e a ∈ I → e b ∉ I → ∀ y,
      IsPartiallySymmetricUpToRank S I (fun x => T' (I.piecewise x y ∘ e)) M0 := by
    intro e heS hea heb y
    have heaS := perm_mem_of_fix heS haS
    have hebS := perm_mem_of_fix heS hbS
    let u := Equiv.swap (e b) b * Equiv.swap (e a) a
    have huS : ∀ x, x ∉ S → u x = x := fix_mul (fix_swap hebS hbS) (fix_swap heaS haS)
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
    refine ((hproto (y ∘ u)).perm_of_map huS huI).congr fun x => ?_
    show T' (I.piecewise (x ∘ u) (y ∘ u)) = T' (I.piecewise x y ∘ e)
    rw [← piecewise_comp_of_map huI, hT'.comp_eq (g := u) (g' := e) huS heS hua hub]
  have hcase2 : ∀ e : Equiv.Perm (Fin d), (∀ x, x ∉ S → e x = x) → e a ∉ I → e b ∈ I → ∀ y,
      IsPartiallySymmetricUpToRank S I (fun x => T' (I.piecewise x y ∘ e)) M0 := by
    intro e heS hea heb y
    have h1 : (e * Equiv.swap a b) a ∈ I := by simpa [Equiv.Perm.mul_apply] using heb
    have h2 : (e * Equiv.swap a b) b ∉ I := by simpa [Equiv.Perm.mul_apply] using hea
    refine (hcase1 _ (fix_mul heS (fix_swap haS hbS)) h1 h2 y).neg.congr fun x => ?_
    have := hT'.comp_add_comp_swap haS hbS (g₁ := e) (g₂ := e * Equiv.swap a b) heS
      (fix_mul heS (fix_swap haS hbS)) (by simp [Equiv.Perm.mul_apply])
      (by simp [Equiv.Perm.mul_apply]) (I.piecewise x y)
    linear_combination -this
  have hpair : ∀ (e : Equiv.Perm (Fin d)), (∀ x, x ∉ S → e x = x) → ∀ y,
      IsPartiallySymmetricUpToRank S I (fun x => T' (I.piecewise x y ∘ e)) (2 * M0) := by
    intro e heS y
    have heaS := perm_mem_of_fix heS haS
    have hebS := perm_mem_of_fix heS hbS
    by_cases hea : e a ∈ I <;> by_cases heb : e b ∈ I
    · obtain ⟨g₁, hg₁S, hg₁a, hg₁b⟩ := exists_perm_fix_pair hab
        (fun h : e a = b => hbI (h ▸ hea)) haS hbS heaS hbS
      obtain ⟨g₂, hg₂S, hg₂a, hg₂b⟩ := exists_perm_fix_pair hab
        (fun h : b = e b => hbI (h ▸ heb)) haS hbS hbS hebS
      have h1 := hcase1 g₁ hg₁S (by rw [hg₁a]; exact hea) (by rw [hg₁b]; exact hbI) y
      have h2 := hcase2 g₂ hg₂S (by rw [hg₂a]; exact hbI) (by rw [hg₂b]; exact heb) y
      refine ((h1.add h2).congr fun x => ?_).mono (by omega)
      have hne' : g₂ b ≠ g₁ a := by
        rw [hg₂b, hg₁a]; exact fun h => hab (e.injective h.symm)
      exact hT'.comp_add_comp hab hac hbc haS hbS hcS (g₁ := g₁) (g₂ := g₂) (g₃ := e) hg₁S
        hg₂S heS hg₁a (by rw [hg₁b, hg₂a]) (by rw [hg₂b]) hne' _
    · exact (hcase1 e heS hea heb y).mono (by omega)
    · exact (hcase2 e heS hea heb y).mono (by omega)
    · refine (IsPartiallySymmetricUpToRank.of_symmetric ?_ ?_).mono (Nat.zero_le _)
      · have := (hT'm.comp_perm e).slice I y
        rwa [map_univ_perm, inter_univ] at this
      · intro v hv x
        have hvS : ∀ i, i ∉ S → v i = i := fun i hi => hv i fun h => hi (mem_inter.1 h).2
        have hvI : ∀ i, i ∉ I → v i = i := fun i hi => hv i fun h => hi (mem_inter.1 h).1
        show T' (I.piecewise (x ∘ v) y ∘ e) = T' (I.piecewise x y ∘ e)
        rw [piecewise_comp_perm v hvI x y]
        have e1 : (I.piecewise x y ∘ v) ∘ e = (I.piecewise x y ∘ e) ∘ ⇑(e⁻¹ * v * e) :=
          comp_conj _ _ _
        rw [e1, hT'.1 _ (fix_mul (fix_mul (fix_inv heS) hvS) heS)
          (by simp [Equiv.Perm.mul_apply, hvI _ hea])
          (by simp [Equiv.Perm.mul_apply, hvI _ heb])]
  let tneg : {I' // I' ∈ 𝒮} × κ₀ → Term K V d := fun p =>
    ((r p.2).perm (π p.1.1)).withCoeff (-(r p.2).c)
  let tpos : {I' // I' ∈ 𝒮} × κ₀ → Term K V d := fun p =>
    ((r p.2).perm (Equiv.swap a b * π p.1.1)).withCoeff (id (r p.2).c)
  have hneg : ∀ (p : {I' // I' ∈ 𝒮} × κ₀) h,
      (tneg p).eval h = -(r p.2).eval (h ∘ π p.1.1) := by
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
  have hB' : ∀ z : Fin d → V,
      B z = ∑ p : {I' // I' ∈ 𝒮} × κ₀, (r p.2).eval (z ∘ π p.1.1) := by
    intro z
    rw [Fintype.sum_prod_type]
    show ∑ I' ∈ 𝒮, C (z ∘ π I') = _
    rw [← Finset.sum_coe_sort 𝒮]
    exact Finset.sum_congr rfl fun I' _ => hreval _
  have hπS : ∀ p : {I' // I' ∈ 𝒮} × κ₀, ∀ x, x ∉ S → π p.1.1 x = x := fun p =>
    (hπ p.1.1 p.1.2).1
  have hτS : ∀ p : {I' // I' ∈ 𝒮} × κ₀, ∀ x, x ∉ S → (Equiv.swap a b * π p.1.1) x = x :=
    fun p => fix_mul (fix_swap haS hbS) (hπS p)
  have hnew : ∀ (σ : Equiv.Perm (Fin d)), (∀ x, x ∉ S → σ x = x) → ∀ J : Finset (Fin d),
      J.card = s → J ∉ orbitFixing S I →
      (∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) →
        HasPartiallySymmetricFactor S t (J.map g.toEmbedding)) →
      HasPartiallySymmetricFactor S r (J.map σ.symm.toEmbedding) := by
    intro σ hσ J hJs hJI hJt
    have hσs : ∀ x, x ∉ S → σ.symm x = x := fun x hx => by
      rw [Equiv.symm_apply_eq]; exact (hσ x hx).symm
    refine hrsym _ (by rw [card_map, hJs]) (fun h => hJI ?_) (hJt σ.symm hσs)
    rw [← h]
    have := map_mem_orbitFixing (self_mem_orbitFixing S (J.map σ.symm.toEmbedding)) hσ
    have e := Term.map_map_symm J σ.symm
    rw [Equiv.symm_symm] at e
    rwa [e] at this
  refine ⟨B, hBm, hBinv, hBdec, ι ⊕ ({I' // I' ∈ 𝒮} × κ₀) ⊕ ({I' // I' ∈ 𝒮} × κ₀),
    inferInstance, Sum.elim t (Sum.elim tneg tpos), ?_, ⟨fun k => ?_, fun h _ => ?_⟩, ?_, ?_, ?_,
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
    have hJ' : ∀ σ : Equiv.Perm (Fin d), s < (J.map σ.symm.toEmbedding).card := fun σ => by
      rw [card_map]; exact hJ
    rcases k with k | p | p
    · exact hsym J hJ k hk
    · exact hasPartiallySymmetricFactor_perm (r := fun p : {I' // I' ∈ 𝒮} × κ₀ => r p.2)
        (hπS p) (fun p => -(r p.2).c)
        (fun p' hp' => hrsym _ (hJ' _).le (fun h => by
          have := hJ' (π p.1.1); rw [h, hI] at this; omega)
          (hsym _ (hJ' _)) p'.2 hp') p hk
    · exact hasPartiallySymmetricFactor_perm (r := fun p : {I' // I' ∈ 𝒮} × κ₀ => r p.2)
        (hτS p) (fun p => id (r p.2).c)
        (fun p' hp' => hrsym _ (hJ' _).le (fun h => by
          have := hJ' (Equiv.swap a b * π p.1.1); rw [h, hI] at this; omega)
          (hsym _ (hJ' _)) p'.2 hp') p hk
  · intro k J hJ hSJ
    have hrno : ∀ k B, B ∈ (r k).P → ¬S ⊆ B := fun k B hB hSB =>
      (hrsub k B hB).elim (fun h => hbI (h (hSB hbS))) fun ⟨μ, h⟩ => hno μ B h hSB
    rcases k with k | p | p
    · exact hno k J hJ hSJ
    · exact not_subset_of_mem_perm (hπS p) (hrno p.2) hJ hSJ
    · exact not_subset_of_mem_perm (hτS p) (hrno p.2) hJ hSJ
  · intro J hJs hJI hJt k hk
    rcases k with k | p | p
    · have := hJt 1 fun _ _ => rfl
      rw [map_one_perm] at this
      exact this k hk
    · exact hasPartiallySymmetricFactor_perm (r := fun p : {I' // I' ∈ 𝒮} × κ₀ => r p.2)
        (hπS p) (fun p => -(r p.2).c)
        (fun p' hp' => hnew _ (hπS p) J hJs hJI hJt p'.2 hp') p hk
    · exact hasPartiallySymmetricFactor_perm (r := fun p : {I' // I' ∈ 𝒮} × κ₀ => r p.2)
        (hτS p) (fun p => id (r p.2).c)
        (fun p' hp' => hnew _ (hτS p) J hJs hJI hJt p'.2 hp') p hk
  · intro y _
    obtain ⟨g, hgS, hg⟩ := mem_orbitFixing.1 hI'
    have h1 := (hpair g⁻¹ (fix_inv hgS) (y ∘ g)).perm hgS
    rw [hg] at h1
    refine h1.congr fun x => ?_
    show T' (I.piecewise (x ∘ g) (y ∘ g) ∘ ⇑g⁻¹) = T' (I'.piecewise x y)
    rw [← piecewise_comp_of_map hg]
    congr 1
    funext i
    exact congrArg (I'.piecewise x y) (perm_apply_inv g i)

end B0117
