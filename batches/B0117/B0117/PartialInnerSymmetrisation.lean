module

public import B0117.InnerSymmetrisation
public import B0117.PartialOrbitCorrection

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem perm_eq_one_of_card_le_one {B : Finset (Fin d)} (hB : B.card ≤ 1)
    {σ : Equiv.Perm (Fin d)} (hσ : ∀ i, i ∉ B → σ i = i) : σ = 1 := by
  refine Equiv.ext fun i => ?_
  rw [Equiv.Perm.one_apply]
  by_cases hi : i ∈ B
  · by_cases hσi : σ i ∈ B
    · exact card_le_one.1 hB _ hσi _ hi
    · have e : σ i = i := σ.injective (hσ _ hσi)
      exact absurd (by rw [e]; exact hi) hσi
  · exact hσ i hi

omit [Field K] [AddCommGroup V] [Module K V] in
theorem hasPartiallySymmetricFactor_of_card_le_one (S : Finset (Fin d)) {ι : Type}
    (t : ι → Term K V d) {J : Finset (Fin d)} (hJ : (J ∩ S).card ≤ 1) :
    HasPartiallySymmetricFactor S t J := fun _ _ σ hσ h => by
  rw [perm_eq_one_of_card_le_one hJ hσ]
  rfl

theorem subset_map_of_fix {S J : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (hg : ∀ x, x ∉ S → g x = x) (h : S ⊆ J) : S ⊆ J.map g.toEmbedding := by
  have e := (map_subset_map (f := g.toEmbedding)).2 h
  rwa [map_eq_self_of_fix hg] at e

theorem not_subset_map_of_fix {S J : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (hg : ∀ x, x ∉ S → g x = x) (h : ¬S ⊆ J) : ¬S ⊆ J.map g.toEmbedding := fun h' => h (by
  have e := subset_map_of_fix (fix_inv hg) h'
  rwa [map_map_perm, inv_mul_cancel, map_one_perm] at e)

theorem exists_level_symmetrisation {S : Finset (Fin d)} {a b c : Fin d} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (s : ℕ) :
    ∀ n : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (T : (Fin d → V) → K), IsMultilinearOn univ T → IsPartialCocycleForm S a b c T →
      ∀ (w : ℕ) {ι : Type} [Fintype ι] (t : ι → Term K V d), IsExpansion Set.univ T w t →
      (∀ J : Finset (Fin d), s < J.card → HasPartiallySymmetricFactor S t J) →
      (∀ k J, J ∈ (t k).P → ¬S ⊆ J) →
      ∀ F : Finset (Finset (Fin d)), F.card ≤ n →
      (∀ J : Finset (Fin d), J.card = s → J ∉ F → ∀ g : Equiv.Perm (Fin d),
        (∀ x, x ∉ S → g x = x) → HasPartiallySymmetricFactor S t (J.map g.toEmbedding)) →
      ∃ B : (Fin d → V) → K, IsMultilinearOn univ B ∧
        (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
          ∀ h, B (h ∘ u) = B h) ∧
        DecompOn Set.univ univ B (polyBound C (Fintype.card ι)) ∧
        ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
          Fintype.card κ ≤ polyBound C (Fintype.card ι) ∧
          IsExpansion Set.univ (fun h => T h - (B h - B (h ∘ Equiv.swap a b))) w t' ∧
          (∀ J : Finset (Fin d), s < J.card → HasPartiallySymmetricFactor S t' J) ∧
          (∀ k J, J ∈ (t' k).P → ¬S ⊆ J) ∧
          ∀ J : Finset (Fin d), J.card = s → HasPartiallySymmetricFactor S t' J := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, fun K V _ _ _ T _ _ w ι _ t ht hs hno F hF hgood => ⟨fun _ => 0,
      IsMultilinearOn.zero, fun _ _ _ _ => rfl, DecompOn.zero.mono (Nat.zero_le _), ι,
      inferInstance, t, le_polyBound_one _, ⟨ht.1, fun h hh => by simp [ht.2 h hh]⟩, hs, hno,
      fun J hJ => ?_⟩⟩
    have hF0 : F = ∅ := card_eq_zero.1 (by omega)
    have := hgood J hJ (by rw [hF0]; exact notMem_empty J) 1 fun _ _ => rfl
    rwa [map_one_perm] at this
  | succ n ih =>
    obtain ⟨C₁, h₁⟩ := ih
    obtain ⟨Cf, hCf⟩ := polyBounded_inner_step d
    set D := C₁ * (1 + Cf) ^ C₁ + Cf * C₁ with hD
    refine ⟨Cf + D + C₁, fun K V _ _ _ T hTm hT w ι _ t ht hs hno F hF hgood => ?_⟩
    by_cases hFe : F = ∅
    · obtain ⟨B, hBm, hBi, hBd, κ, _, t', hκ, ht', hs', hno', hJ'⟩ :=
        h₁ K V T hTm hT w t ht hs hno F (by rw [hFe]; simp) hgood
      exact ⟨B, hBm, hBi, hBd.mono (polyBound_mono (by omega) le_rfl), κ, inferInstance, t',
        hκ.trans (polyBound_mono (by omega) le_rfl), ht', hs', hno', hJ'⟩
    obtain ⟨J, hJF⟩ := nonempty_iff_ne_empty.2 hFe
    by_cases htriv : J.card ≠ s ∨ S ⊆ J ∨ (J ∩ S).card ≤ 1
    · have hgood' : ∀ J' : Finset (Fin d), J'.card = s → J' ∉ F.erase J →
          ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) →
            HasPartiallySymmetricFactor S t (J'.map g.toEmbedding) := by
        intro J' hJ's hJ'F g hg
        by_cases hJJ : J' = J
        · rw [hJJ] at hJ's ⊢
          rcases htriv with h | h | h
          · exact absurd hJ's h
          · exact fun k hk => absurd (subset_map_of_fix hg h) (hno k _ hk)
          · exact hasPartiallySymmetricFactor_of_card_le_one S t
              (by rw [← inter_map_of_fix hg, card_map]; exact h)
        · exact hgood J' hJ's (fun h => hJ'F (mem_erase.2 ⟨hJJ, h⟩)) g hg
      obtain ⟨B, hBm, hBi, hBd, κ, _, t', hκ, ht', hs', hno', hJ'⟩ :=
        h₁ K V T hTm hT w t ht hs hno (F.erase J) (by rw [card_erase_of_mem hJF]; omega) hgood'
      exact ⟨B, hBm, hBi, hBd.mono (polyBound_mono (by omega) le_rfl), κ, inferInstance, t',
        hκ.trans (polyBound_mono (by omega) le_rfl), ht', hs', hno', hJ'⟩
    simp only [not_or, not_le, ne_eq, not_not] at htriv
    obtain ⟨hJs, hSJ, hJS⟩ := htriv
    obtain ⟨x, hx⟩ : (J ∩ S).Nonempty := card_pos.1 (by omega)
    obtain ⟨y, hyS, hyJ⟩ := not_subset.1 hSJ
    have hxJ := (mem_inter.1 hx).1
    have hxy : x ≠ y := fun e => hyJ (e ▸ hxJ)
    obtain ⟨g₀, hg₀, hg₀x, hg₀y⟩ := exists_perm_fix_pair hxy hab (mem_inter.1 hx).2 hyS haS hbS
    obtain ⟨I, hIdef⟩ : ∃ I, I = J.map g₀.toEmbedding := ⟨_, rfl⟩
    have hIs : I.card = s := by rw [hIdef, card_map, hJs]
    have haI : a ∈ I := by rw [hIdef, ← hg₀x]; exact mem_map_of_mem _ hxJ
    have hbI : b ∉ I := fun hb => hyJ (by
      rw [hIdef, mem_map_equiv, ← hg₀y, Equiv.symm_apply_apply] at hb
      exact hb)
    have hSI : ¬S ⊆ I := by rw [hIdef]; exact not_subset_map_of_fix hg₀ hSJ
    have hJO : J ∈ orbitFixing S I :=
      mem_orbitFixing.2 ⟨g₀⁻¹, fix_inv hg₀, by
        rw [hIdef, map_map_perm, inv_mul_cancel, map_one_perm]⟩
    obtain ⟨B₂, hB₂m, hB₂i, hB₂d, κ₂, _, t₂, hκ₂, ht₂, hs₂, hno₂, hpres₂, hSP₂⟩ :=
      exists_partial_orbit_correction hab hac hbc haS hbS hcS hTm hT ht hs hno hIs haI hbI
    set T₁ : (Fin d → V) → K := fun h => T h - (B₂ h - B₂ (h ∘ Equiv.swap a b)) with hT₁def
    have hT₁m : IsMultilinearOn univ T₁ := by
      refine hTm.sub (hB₂m.sub ?_)
      have := hB₂m.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₁ : IsPartialCocycleForm S a b c T₁ :=
      hT.sub (isPartialCocycleForm_of_invariant hab hac hbc haS hbS hcS hB₂i)
    set N₂ := 2 * (3 * Fintype.card ι * Fintype.card ι + Fintype.card ι +
      2 * 2 ^ d * Fintype.card ι)
    let F₀ := orbitFixing S I
    obtain ⟨κ₃, _, t₃, hκ₃, ht₃, hs₃, hF₃, hB₃, hO₃⟩ := symmetrise_sets_partial S Set.univ N₂ w s
      F₀ (fun I' hI' => by
        obtain ⟨g, -, rfl⟩ := mem_orbitFixing.1 hI'
        rw [card_map]; exact hIs)
      (fun I' hI' => hSP₂ I' hI') t₂ ht₂ hs₂
    have hno₃ : ∀ k J', J' ∈ (t₃ k).P → ¬S ⊆ J' := fun k J' hJ' hSJ' =>
      (hB₃ k J' hJ').elim (fun ⟨I', hI', hsub⟩ => by
          obtain ⟨g, hg, rfl⟩ := mem_orbitFixing.1 hI'
          exact not_subset_map_of_fix hg hSI (hSJ'.trans hsub))
        fun ⟨k', h⟩ => hno₂ k' J' h hSJ'
    have hgood₃ : ∀ J' : Finset (Fin d), J'.card = s → J' ∉ F \ F₀ →
        ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) →
          HasPartiallySymmetricFactor S t₃ (J'.map g.toEmbedding) := by
      intro J' hJ's hJ'F g hg
      by_cases hJ'O : J' ∈ F₀
      · exact hF₃ _ (map_mem_orbitFixing hJ'O hg)
      · have hJ'F' : J' ∉ F := fun h => hJ'F (mem_sdiff.2 ⟨h, hJ'O⟩)
        have hO' : J'.map g.toEmbedding ∉ F₀ := fun h => hJ'O (by
          have := map_mem_orbitFixing h (fix_inv hg)
          rwa [map_map_perm, inv_mul_cancel, map_one_perm] at this)
        have hc : (J'.map g.toEmbedding).card = s := by rw [card_map]; exact hJ's
        refine hO₃ _ hc hO' (hpres₂ _ hc hO' fun g' hg' => ?_)
        rw [map_map_perm]
        exact hgood J' hJ's hJ'F' (g' * g) (fix_mul hg' hg)
    have hlt : (F \ F₀).card < F.card := card_lt_card
      ((ssubset_iff_of_subset sdiff_subset).2 ⟨J, hJF, fun h => (mem_sdiff.1 h).2 hJO⟩)
    obtain ⟨B₄, hB₄m, hB₄i, hB₄d, κ₄, _, t₄, hκ₄, ht₄, hs₄, hno₄, hJ₄⟩ :=
      h₁ K V T₁ hT₁m hT₁ w t₃ ht₃ hs₃ hno₃ (F \ F₀) (by omega) hgood₃
    have hFc : F₀.card ≤ 2 ^ d := by
      have := card_le_univ F₀
      rwa [Fintype.card_finset, Fintype.card_fin] at this
    have hf : Fintype.card κ₃ + 2 ^ d * Fintype.card ι ≤
        polyBound Cf (Fintype.card ι) := by
      refine le_trans ?_ (hCf (Fintype.card ι))
      have e1 : Fintype.card κ₃ ≤ (Fintype.card κ₂ + 1 + N₂) ^ (3 ^ F₀.card) := by omega
      have e2 : (Fintype.card κ₂ + 1 + N₂) ^ (3 ^ F₀.card) ≤
          (Fintype.card ι + 2 * 2 ^ d * Fintype.card ι ^ 3 + 1 + N₂) ^ (3 ^ (2 ^ d)) :=
        (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hFc))
      have e3 := e1.trans e2
      simp only [N₂] at e3
      beta_reduce
      exact Nat.add_le_add_right e3 _
    have hR : Fintype.card κ₃ ≤ polyBound Cf (Fintype.card ι) := by omega
    have hcomp : polyBound C₁ (Fintype.card κ₃) ≤ polyBound D (Fintype.card ι) :=
      polyBound_comp hR
    refine ⟨fun h => B₂ h + B₄ h, hB₂m.add hB₄m, fun u hu hua h => by
        show B₂ (h ∘ u) + B₄ (h ∘ u) = B₂ h + B₄ h
        rw [hB₂i u hu hua, hB₄i u hu hua], ?_, κ₄, inferInstance, t₄,
      hκ₄.trans (hcomp.trans (polyBound_mono (by omega) le_rfl)),
      ⟨ht₄.1, fun h hh => by rw [← ht₄.2 h hh]; simp only [T₁]; ring⟩, hs₄, hno₄, hJ₄⟩
    exact (hB₂d.add hB₄d).mono ((polyBound_add
      (by omega : 2 ^ d * Fintype.card ι ≤ polyBound Cf (Fintype.card ι)) hcomp).trans
      (polyBound_mono (by omega) le_rfl))

theorem partial_inner_symmetrisation {S : Finset (Fin d)} {a b c : Fin d} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) :
    ∀ n : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (T : (Fin d → V) → K), IsMultilinearOn univ T → IsPartialCocycleForm S a b c T →
      ∀ (w : ℕ) {ι : Type} [Fintype ι] (t : ι → Term K V d), IsExpansion Set.univ T w t →
      (∀ k J, J ∈ (t k).P → ¬S ⊆ J) →
      ∃ B : (Fin d → V) → K, IsMultilinearOn univ B ∧
        (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
          ∀ h, B (h ∘ u) = B h) ∧
        DecompOn Set.univ univ B (polyBound C (Fintype.card ι)) ∧
        ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
          Fintype.card κ ≤ polyBound C (Fintype.card ι) ∧
          IsExpansion Set.univ (fun h => T h - (B h - B (h ∘ Equiv.swap a b))) w t' ∧
          (∀ k J, J ∈ (t' k).P → ¬S ⊆ J) ∧
          ∀ J : Finset (Fin d), d - n ≤ J.card → HasPartiallySymmetricFactor S t' J := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, fun K V _ _ _ T _ _ w ι _ t ht hno => ⟨fun _ => 0, IsMultilinearOn.zero,
      fun _ _ _ _ => rfl, DecompOn.zero.mono (Nat.zero_le _), ι, inferInstance, t,
      le_polyBound_one _, ⟨ht.1, fun h hh => by simp [ht.2 h hh]⟩, hno, fun J hJ => ?_⟩⟩
    have hJ' : J = univ := eq_univ_of_card J (by have := card_le_of_fin J; simp; omega)
    subst hJ'
    exact hasPartiallySymmetricFactor_univ S t fun k => ⟨(ht.1 k).1, (ht.1 k).2.1⟩
  | succ n ih =>
    obtain ⟨C₁, h₁⟩ := ih
    obtain ⟨C₂, h₂⟩ := exists_level_symmetrisation hab hac hbc haS hbS hcS (d - n - 1) (2 ^ d)
    set D := C₂ * (1 + C₁) ^ C₂ + C₁ * C₂ with hD
    refine ⟨C₁ + D, fun K V _ _ _ T hTm hT w ι _ t ht hno => ?_⟩
    obtain ⟨B₁, hB₁m, hB₁i, hB₁d, κ₁, _, t₁, hκ₁, ht₁, hno₁, hs₁⟩ := h₁ K V T hTm hT w t ht hno
    set T₁ : (Fin d → V) → K := fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) with hT₁def
    have hT₁m : IsMultilinearOn univ T₁ := by
      refine hTm.sub (hB₁m.sub ?_)
      have := hB₁m.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₁ : IsPartialCocycleForm S a b c T₁ :=
      hT.sub (isPartialCocycleForm_of_invariant hab hac hbc haS hbS hcS hB₁i)
    obtain ⟨B₂, hB₂m, hB₂i, hB₂d, κ₂, _, t₂, hκ₂, ht₂, hs₂, hno₂, hJ₂⟩ :=
      h₂ K V T₁ hT₁m hT₁ w t₁ ht₁ (fun J hJ => hs₁ J (by omega)) hno₁ univ
        (by rw [card_univ, Fintype.card_finset, Fintype.card_fin])
        (fun J _ hJ => absurd (mem_univ J) hJ)
    have hcomp : polyBound C₂ (Fintype.card κ₁) ≤ polyBound D (Fintype.card ι) :=
      polyBound_comp hκ₁
    refine ⟨fun h => B₁ h + B₂ h, hB₁m.add hB₂m, fun u hu hua h => by
        show B₁ (h ∘ u) + B₂ (h ∘ u) = B₁ h + B₂ h
        rw [hB₁i u hu hua, hB₂i u hu hua],
      (hB₁d.add hB₂d).mono (polyBound_add (le_refl (polyBound C₁ (Fintype.card ι))) hcomp),
      κ₂, inferInstance, t₂, hκ₂.trans (hcomp.trans (polyBound_mono (by omega) le_rfl)),
      ⟨ht₂.1, fun h hh => by rw [← ht₂.2 h hh]; simp only [T₁]; ring⟩, hno₂, fun J hJ => ?_⟩
    by_cases hJs : J.card = d - n - 1
    · exact hJ₂ J hJs
    · exact hs₂ J (by omega)

end B0117
