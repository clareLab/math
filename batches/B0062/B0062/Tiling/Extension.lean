module

public import B0062.Tiling.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0062

noncomputable section

theorem hasFolnerTilings_of_extension {N G Q : Type*} [Group N] [Group G] [Group Q]
    [DecidableEq N] [DecidableEq G] [DecidableEq Q]
    (ι : N →* G) (π : G →* Q) (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ∀ g, π g = 1 ↔ g ∈ ι.range) (hN : HasFolnerTilings N) (hQ : HasFolnerTilings Q) :
    HasFolnerTilings G := by
  intro E δ hδ
  set s : Q → G := Function.surjInv hπ
  have hs : ∀ q, π (s q) = q := Function.surjInv_eq hπ
  have hπι : ∀ n, π (ι n) = 1 := fun n => (hex _).mpr ⟨n, rfl⟩
  obtain ⟨TQ, CQ, hTQ, hTQne, hTQinv⟩ := hQ (E.image π) (δ / 2) (half_pos hδ)
  have hm : ∀ e q, ∃ n, ι n = (s (π e * q))⁻¹ * e * s q := by
    intro e q
    refine (hex _).mp ?_
    rw [map_mul, map_mul, map_inv, hs, hs]
    group
  choose m hm using hm
  obtain ⟨TN, CN, hTN, hTNne, hTNinv⟩ :=
    hN ((E ×ˢ TQ).image fun p => m p.1 p.2) (δ / 2) (half_pos hδ)
  have hF : Function.Injective fun p : Q × N => s p.1 * ι p.2 := by
    rintro ⟨q, n⟩ ⟨q', n'⟩ h
    change s q * ι n = s q' * ι n' at h
    have hq : q = q' := by
      have h1 := congrArg π h
      rwa [map_mul, map_mul, hs, hs, hπι, hπι, mul_one, mul_one] at h1
    subst hq
    rw [hι (mul_left_cancel h)]
  refine ⟨(TQ ×ˢ TN).image fun p => s p.1 * ι p.2,
    {g | ∃ c ∈ CN, ∃ d ∈ CQ, g = ι c * s d}, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨⟨q, d⟩, ⟨hq, hd, hqd⟩, huQ⟩ := hTQ (π g)
    change q ∈ TQ at hq
    change d ∈ CQ at hd
    change q * d = π g at hqd
    have hy : π ((s q)⁻¹ * g * (s d)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, map_inv, hs, hs, ← hqd]
      group
    obtain ⟨y, hyy⟩ := (hex _).mp hy
    obtain ⟨⟨n, c⟩, ⟨hn, hc, hnc⟩, huN⟩ := hTN y
    change n ∈ TN at hn
    change c ∈ CN at hc
    change n * c = y at hnc
    refine ⟨(s q * ι n, ι c * s d), ⟨?_, ⟨c, hc, d, hd, rfl⟩, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨(q, n), Finset.mem_product.mpr ⟨hq, hn⟩, rfl⟩
    · show s q * ι n * (ι c * s d) = g
      have h1 : ι n * ι c = (s q)⁻¹ * g * (s d)⁻¹ := by rw [← map_mul, hnc, hyy]
      calc s q * ι n * (ι c * s d) = s q * (ι n * ι c) * s d := by group
        _ = g := by rw [h1]; group
    · rintro ⟨p1, p2⟩ ⟨hp1, hp2, hp⟩
      change p1 ∈ (TQ ×ˢ TN).image (fun p => s p.1 * ι p.2) at hp1
      change ∃ c ∈ CN, ∃ d ∈ CQ, p2 = ι c * s d at hp2
      change p1 * p2 = g at hp
      obtain ⟨⟨q₁, n₁⟩, hqn, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨c₁, hc₁, d₁, hd₁, rfl⟩ := hp2
      rw [Finset.mem_product] at hqn
      change s q₁ * ι n₁ * (ι c₁ * s d₁) = g at hp
      have hπ1 : q₁ * d₁ = π g := by
        rw [← hp, map_mul, map_mul, map_mul, hs, hs, hπι, hπι, mul_one, one_mul]
      have h1 := huQ (q₁, d₁) ⟨hqn.1, hd₁, hπ1⟩
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have hnc1 : n₁ * c₁ = y := by
        apply hι
        rw [map_mul, hyy, ← hp]
        group
      have h2 := huN (n₁, c₁) ⟨hqn.2, hc₁, hnc1⟩
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rfl
  · obtain ⟨q, hq⟩ := hTQne
    obtain ⟨n, hn⟩ := hTNne
    exact ⟨s q * ι n, Finset.mem_image.mpr ⟨(q, n), Finset.mem_product.mpr ⟨hq, hn⟩, rfl⟩⟩
  · have hsub : bdry E ((TQ ×ˢ TN).image fun p => s p.1 * ι p.2) ⊆
        ((bdry (E.image π) TQ ×ˢ TN) ∪
          (TQ ×ˢ bdry ((E ×ˢ TQ).image fun p => m p.1 p.2) TN)).image
          fun p => s p.1 * ι p.2 := by
      intro x hx
      rw [mem_bdry] at hx
      obtain ⟨hxT, e, he, hex'⟩ := hx
      obtain ⟨⟨q, n⟩, hqn, rfl⟩ := Finset.mem_image.mp hxT
      rw [Finset.mem_product] at hqn
      refine Finset.mem_image.mpr ⟨(q, n), ?_, rfl⟩
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
      by_cases h1 : π e * q ∈ TQ
      · right
        refine ⟨hqn.1, ?_⟩
        rw [mem_bdry]
        refine ⟨hqn.2, m e q,
          Finset.mem_image.mpr ⟨(e, q), Finset.mem_product.mpr ⟨he, hqn.1⟩, rfl⟩,
          fun h2 => hex' ?_⟩
        have h3 : e * (s q * ι n) = s (π e * q) * ι (m e q * n) := by
          rw [map_mul, hm e q]
          group
        show e * (s q * ι n) ∈ _
        rw [h3]
        exact Finset.mem_image.mpr ⟨(π e * q, m e q * n), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩
      · left
        refine ⟨?_, hqn.2⟩
        rw [mem_bdry]
        exact ⟨hqn.1, π e, Finset.mem_image_of_mem _ he, h1⟩
    have hcard := (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_union_le _ _))
    rw [Finset.card_product, Finset.card_product] at hcard
    rw [Finset.card_image_of_injective _ hF, Finset.card_product]
    have hc : ((bdry E ((TQ ×ˢ TN).image fun p => s p.1 * ι p.2)).card : ℝ) ≤
        (bdry (E.image π) TQ).card * TN.card +
          TQ.card * (bdry ((E ×ˢ TQ).image fun p => m p.1 p.2) TN).card := by
      exact_mod_cast hcard
    have h1 := mul_le_mul_of_nonneg_right hTQinv (Nat.cast_nonneg TN.card : (0 : ℝ) ≤ TN.card)
    have h2 := mul_le_mul_of_nonneg_left hTNinv (Nat.cast_nonneg TQ.card : (0 : ℝ) ≤ TQ.card)
    push_cast
    linarith

end

end B0062
