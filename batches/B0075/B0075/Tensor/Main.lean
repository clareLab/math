module

public import B0075.Tensor.LastCoordinate
public import B0075.Tensor.Product
public import B0075.Tensor.Reduction

@[expose] public section

namespace B0075

open Finset Module

theorem nonempty_of_card_le_mul_card {β : Type*} [Fintype β] [Nonempty β] {L : ℕ}
    {B : Finset β} (hB : Fintype.card β ≤ L * B.card) : B.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  rw [card_empty, mul_zero] at hB
  exact absurd hB (Nat.not_le.2 Fintype.card_pos)

variable {α : Type*} [LinearOrder α] [Fintype α]

theorem exists_iteration {S : Finset α} {e : α} (he : e ∈ S)
    (hsub : ∀ T ⊂ S, ExistsLowRankDistribution T) (𝒥 : Finset (Finset α)) :
    𝒥 ⊆ (S.erase e).powerset.erase ∅ →
    (∀ J ∈ 𝒥, ∀ J' ∈ (S.erase e).powerset.erase ∅, J ⊆ J' → J' ∈ 𝒥) →
    ∀ q L k : ℕ, ∃ (K c : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (F : Type) [Field F] [Fintype F],
      Fintype.card F = q → ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
        (B : Finset (α → V)), Fintype.card (α → V) ≤ L * B.card →
        ∀ (Wt : Submodule F ((α → V) → F)) (Wl Wr : Finset α → Submodule F ((α → V) → F)),
          Wt ≤ forms S → finrank F Wt ≤ k → (∀ J, Wl J ≤ forms J ∧ finrank F (Wl J) ≤ k) →
          (∀ J, Wr J ≤ forms (S \ J) ∧ finrank F (Wr J) ≤ k) →
          ∃ w : (α → V) → ℝ, IsProbability w ∧ (∀ u, w u ≠ 0 → InBoundedSpan (F := F) S (↑B) c u) ∧
            ∃ (Wt' : Submodule F ((α → V) → F)) (Wl' Wr' : Finset α → Submodule F ((α → V) → F)),
              Wt' ≤ forms S ∧ finrank F Wt' ≤ K ∧
              (∀ J, Wl' J ≤ forms J ∧ finrank F (Wl' J) ≤ K) ∧
              (∀ J, Wr' J ≤ forms (S \ J) ∧ finrank F (Wr' J) ≤ K) ∧
              ∀ r ∈ forms S, InReducedSpan S e 𝒥 Wt Wl Wr k r → 1 - ε ≤ vanishingProb w r →
                InReducedSpan S e ∅ Wt' Wl' Wr' K r := by
  induction 𝒥 using Finset.strongInduction with
  | H 𝒥 ih =>
  intro h𝒥 hup q L k
  rcases 𝒥.eq_empty_or_nonempty with h0 | hne
  · subst h0
    refine ⟨k, 1, 1, one_pos, fun F _ _ _ V _ _ _ B hB Wt Wl Wr hWt hWtk hWl hWr => ?_⟩
    classical
    have hBne : B.Nonempty := nonempty_of_card_le_mul_card hB
    refine ⟨uniform B, isProbability_uniform hBne, fun u hu => inBoundedSpan_self
      (mem_coe.2 (mem_of_uniform_ne_zero hu)), Wt, Wl, Wr, hWt, hWtk, hWl, hWr,
      fun r _ hr _ => hr⟩
  · obtain ⟨I, hI, hImin⟩ := exists_min_image 𝒥 Finset.card hne
    have hmin : ∀ J ∈ 𝒥, ¬ J ⊂ I := fun J hJ hJI =>
      absurd (hImin J hJ) (Nat.not_le.2 (card_lt_card hJI))
    have hIP := h𝒥 hI
    have hIS' : I ⊆ S.erase e := mem_powerset.1 (mem_erase.1 hIP).2
    have hIS : I ⊆ S := hIS'.trans (erase_subset e S)
    have hIne : I.Nonempty := nonempty_iff_ne_empty.2 (mem_erase.1 hIP).1
    have heI : e ∉ I := fun h => (mem_erase.1 (hIS' h)).1 rfl
    have hIss : I ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hIS, fun h => heI (h ▸ he)⟩
    have hIcss : S \ I ⊂ S := sdiff_ssubset hIS hIne
    have h𝒥' : 𝒥.erase I ⊆ (S.erase e).powerset.erase ∅ := (erase_subset I 𝒥).trans h𝒥
    have hup' : ∀ J ∈ 𝒥.erase I, ∀ J' ∈ (S.erase e).powerset.erase ∅, J ⊆ J' →
        J' ∈ 𝒥.erase I := by
      intro J hJ J' hJ' hJJ'
      refine mem_erase.2 ⟨fun h => ?_, hup J (mem_of_mem_erase hJ) J' hJ' hJJ'⟩
      subst h
      exact hmin J (mem_of_mem_erase hJ) (Finset.ssubset_iff_subset_ne.2 ⟨hJJ', ne_of_mem_erase hJ⟩)
    obtain ⟨K₁, K₂, c₁, ε₁, hε₁, hC⟩ :=
      exists_product_distribution hIS (hsub I hIss) (hsub (S \ I) hIcss) q L k
    obtain ⟨K, ε₂, hε₂, hA⟩ := exists_reduction_step he h𝒥 hup hI hmin k K₁ K₂ hε₁
    obtain ⟨K', c₂, ε₃, hε₃, hR⟩ := ih (𝒥.erase I) (erase_ssubset hI) h𝒥' hup' q L K
    refine ⟨K', max c₁ c₂, min ε₂ ε₃ / 2, by positivity,
      fun F _ _ hq V _ _ _ B hB Wt Wl Wr hWt hWtk hWl hWr => ?_⟩
    obtain ⟨w₀, ws, hw₀, h1, h2, h3, h4⟩ := hC F hq V B hB Wl hWl
    obtain ⟨Wt₁, Wl₁, Wr₁, hWt₁, hWt₁k, hWl₁, hWr₁, hRed⟩ :=
      hA F V Wt Wl Wr hWt hWtk hWl hWr w₀ ws hw₀ h1 h2 h3
    obtain ⟨w', hw', hw'c, Wt₂, Wl₂, Wr₂, hWt₂, hWt₂k, hWl₂, hWr₂, hR'⟩ :=
      hR F hq V B hB Wt₁ Wl₁ Wr₁ hWt₁ hWt₁k hWl₁ hWr₁
    have hwI : IsProbability (pushforward (fun p : (α → V) × (α → V) => I.piecewise p.1 p.2)
        (compProd w₀ ws)) :=
      isProbability_pushforward _ (isProbability_compProd hw₀ fun s hs => (h3 s hs).1)
    refine ⟨average (pushforward (fun p : (α → V) × (α → V) => I.piecewise p.1 p.2)
      (compProd w₀ ws)) w', isProbability_average hwI hw',
      fun u hu => inBoundedSpan_of_average_ne_zero (fun u h => ?_) hw'c hu,
      Wt₂, Wl₂, Wr₂, hWt₂, hWt₂k, hWl₂, hWr₂, fun r hr hrC hz => ?_⟩
    · obtain ⟨p, rfl, hp⟩ := exists_of_pushforward_ne_zero h
      obtain ⟨hp1, hp2⟩ := compProd_ne_zero hp
      exact h4 p.1 p.2 hp1 hp2
    · obtain ⟨hzI, hz'⟩ := le_vanishingProb_of_average hwI hw' hz
      have hm1 := min_le_left ε₂ ε₃
      have hm2 := min_le_right ε₂ ε₃
      have hzI' : 1 - ε₂ ≤ ∑ s, w₀ s * vanishingProb (ws s) (contract I s r) := by
        rw [← vanishingProb_piecewise]
        linarith
      exact hR' r hr (hRed r hr hrC hzI') (by linarith)

theorem exists_lowRankDistribution : ∀ S : Finset α, ExistsLowRankDistribution S := by
  intro S
  induction S using Finset.strongInduction with
  | H S hsub =>
  rcases S.eq_empty_or_nonempty with h0 | hne
  · subst h0
    intro q L
    refine ⟨0, 1, 1 / 2, by norm_num, fun F _ _ _ V _ _ _ B hB => ?_⟩
    classical
    have hBne : B.Nonempty := nonempty_of_card_le_mul_card hB
    refine ⟨uniform B, isProbability_uniform hBne, fun u hu => inBoundedSpan_self
      (mem_coe.2 (mem_of_uniform_ne_zero hu)), fun _ => ⊥, fun _ => ⟨bot_le, by simp⟩,
      fun r hr hz => ?_⟩
    obtain ⟨c, rfl⟩ := mem_forms_empty.1 hr
    by_cases hc : c = 0
    · subst hc
      exact Submodule.zero_mem _
    · exfalso
      have h0 : vanishingProb (uniform B) (fun _ : α → V => c) = 0 := by
        unfold vanishingProb
        rw [mass_eq]
        simp [hc]
      linarith
  · set e := S.max' hne
    have he : e ∈ S := max'_mem S hne
    intro q L
    obtain ⟨G₀, k₀, hT⟩ :=
      exists_lastCoordinate_distribution he (hsub (S.erase e) (erase_ssubset he)) q L
    obtain ⟨K', c, ε, hε, hIt⟩ := exists_iteration he hsub ((S.erase e).powerset.erase ∅)
      subset_rfl (fun _ _ _ hJ' _ => hJ') q L (max k₀ G₀)
    refine ⟨K', max 4 c, min (1 / 16) (ε / 2), by positivity,
      fun F _ _ hq V _ _ _ B hB => ?_⟩
    classical
    obtain ⟨w₁, hw₁, hw₁c, W, hWS, hWk, hWdeg⟩ := hT F hq V B hB
    obtain ⟨w₂, hw₂, hw₂c, Wt', Wl', Wr', hWt', hWt'k, hWl', hWr', hR⟩ :=
      hIt F hq V B hB W (fun _ => ⊥) (fun _ => ⊥) hWS (hWk.trans (le_max_left _ _))
        (fun _ => ⟨bot_le, by simp⟩) (fun _ => ⟨bot_le, by simp⟩)
    let Vs : Finset α → Submodule F ((α → V) → F) := fun J =>
      if J ⊆ S then (if J = S then Wt' else if e ∉ J then Wl' J else Wr' (S \ J)) else ⊥
    have hVS : Vs S = Wt' := by simp [Vs]
    have hVl : ∀ J, J ⊆ S → e ∉ J → Vs J = Wl' J := fun J hJS heJ => by
      have hJne : J ≠ S := fun h => heJ (h ▸ he)
      simp [Vs, hJS, hJne, heJ]
    have hVr : ∀ J, J ⊆ S → J ≠ S → e ∈ J → Vs J = Wr' (S \ J) := fun J hJS hJne heJ => by
      simp [Vs, hJS, hJne, heJ]
    refine ⟨average w₁ w₂, isProbability_average hw₁ hw₂,
      fun u hu => inBoundedSpan_of_average_ne_zero hw₁c hw₂c hu, Vs, fun J => ?_,
      fun r hr hz => ?_⟩
    · by_cases hJS : J ⊆ S
      · by_cases hJ : J = S
        · subst hJ
          rw [hVS]
          exact ⟨hWt', hWt'k⟩
        · by_cases heJ : e ∈ J
          · rw [hVr J hJS hJ heJ]
            have h' := hWr' (S \ J)
            rw [Finset.sdiff_sdiff_eq_self hJS] at h'
            exact h'
          · rw [hVl J hJS heJ]
            exact hWl' J
      · have e1 : Vs J = ⊥ := by simp [Vs, hJS]
        rw [e1]
        exact ⟨bot_le, by simp⟩
    · obtain ⟨h1, h2⟩ := le_vanishingProb_of_average hw₁ hw₂ hz
      have hm1 := min_le_left (1 / 16 : ℝ) (ε / 2)
      have hm2 := min_le_right (1 / 16 : ℝ) (ε / 2)
      have hz₁ : 7 / 8 ≤ vanishingProb w₁ r := by linarith
      have hz₂ : 1 - ε ≤ vanishingProb w₂ r := by linarith
      obtain ⟨x, hxW, hdeg⟩ := hWdeg r hr hz₁
      obtain ⟨H, hH, hrx⟩ := hdeg.exists_right
      have hC : InReducedSpan S e ((S.erase e).powerset.erase ∅) W (fun _ => ⊥) (fun _ => ⊥)
          (max k₀ G₀) r := by
        refine ⟨H, fun J => ⟨(hH J).1, (hH J).2.trans (le_max_right _ _)⟩, ?_⟩
        have hrx' : r = x + (r - x) := by abel
        rw [hrx']
        refine Submodule.add_mem_sup ?_ hrx
        unfold fixedPart
        exact Submodule.mem_sup_left hxW
      obtain ⟨H', -, hr'⟩ := hR r hr hC hz₂
      have hSmem : S ∈ S.powerset.erase ∅ :=
        mem_erase.2 ⟨nonempty_iff_ne_empty.1 hne, mem_powerset_self S⟩
      have hle : fixedPart S e ∅ Wt' Wl' Wr' ⊔ (⨆ J ∈ (∅ : Finset (Finset α)), forms J * H' J) ≤
          ⨆ J ∈ S.powerset.erase ∅, Vs J * forms (S \ J) := by
        refine sup_le (sup_le ?_ (iSup₂_le fun J hJ => ?_)) (by simp)
        · refine le_trans (le_of_eq ?_) (le_biSup (fun J => Vs J * forms (S \ J))
            (mem_coe.2 hSmem))
          show Wt' = Vs S * forms (S \ S)
          rw [hVS, sdiff_self, bot_eq_empty, forms_empty, Submodule.mul_one]
        · have hJP := (mem_sdiff.1 hJ).1
          have hJS' : J ⊆ S.erase e := mem_powerset.1 (mem_erase.1 hJP).2
          have hJS : J ⊆ S := hJS'.trans (erase_subset e S)
          have heJ : e ∉ J := fun h => (mem_erase.1 (hJS' h)).1 rfl
          have hJne : J.Nonempty := nonempty_iff_ne_empty.2 (mem_erase.1 hJP).1
          refine sup_le ?_ ?_
          · rw [← hVl J hJS heJ]
            exact le_biSup (fun J => Vs J * forms (S \ J))
              (mem_coe.2 (mem_erase.2 ⟨(mem_erase.1 hJP).1, mem_powerset.2 hJS⟩))
          · have hcS : S \ J ∈ S.powerset.erase ∅ :=
              mem_erase.2 ⟨nonempty_iff_ne_empty.1 ⟨e, mem_sdiff.2 ⟨he, heJ⟩⟩,
                mem_powerset.2 sdiff_subset⟩
            have hcne : S \ J ≠ S := fun h => by
              obtain ⟨i, hi⟩ := hJne
              have := (h.symm ▸ hJS hi : i ∈ S \ J)
              exact (mem_sdiff.1 this).2 hi
            have h' := hVr (S \ J) sdiff_subset hcne (mem_sdiff.2 ⟨he, heJ⟩)
            rw [Finset.sdiff_sdiff_eq_self hJS] at h'
            refine le_trans (le_of_eq ?_) (le_biSup
              (fun J => Vs J * forms (S \ J)) (mem_coe.2 hcS))
            show forms J * Wr' J = Vs (S \ J) * forms (S \ (S \ J))
            rw [h', Finset.sdiff_sdiff_eq_self hJS, Submodule.mul_comm]
      exact hle hr'

end B0075
