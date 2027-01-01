module

public import B0194.Rank.CosetHeight

@[expose] public noncomputable section

namespace B0194

open Multiplicative Filter
open scoped Classical

universe u

variable {G I : Type u} [Group G] (P : FiniteQuotientFamily G I) {ω : Ultrafilter I}

theorem FiniteQuotientFamily.exists_nonconstant_degree (h : P.Growing ω)
    (T : Finset G) (a : G) (ha : a ∈ T) (hn : ∃ g ∈ T, g ≠ a) :
    ∃ f : G → ℤ, f a = 0 ∧ (∃ g ∈ T, f g ≠ 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ i in (ω : Filter I),
        ∃ (S U : Finset (P.Q i)) (b c : P.Q i → ℤ), S.Nonempty ∧
          (U.card : ℝ) ≤ (1 + δ) * S.card ∧
          ∀ g ∈ T, ∀ x ∈ S, (P.π i g)⁻¹ * x ∈ U ∧
            c ((P.π i g)⁻¹ * x) = b x + f g := by
  let r := fun g : G => a * g⁻¹
  let F := T.image r
  let H := Subgroup.closure (F : Set G)
  have hs : ∀ g ∈ T, r g ∈ H :=
    fun g hg => Subgroup.subset_closure (Finset.mem_image_of_mem r hg)
  have hne : H ≠ ⊥ := by
    obtain ⟨g, hg, hg'⟩ := hn
    intro he
    have hh := hs g hg
    rw [he] at hh
    exact hg' (mul_inv_eq_one.mp hh).symm
  have hfg : H.FG := (Subgroup.fg_iff _).mpr ⟨F, rfl, F.finite_toSet⟩
  obtain ⟨χ, hc, he⟩ := P.exists_height H hfg (h H hne hfg)
  let t (g : G) : H := if hg : g ∈ T then ⟨r g, hs g hg⟩ else 1
  have ht (g : G) (hg : g ∈ T) : (t g).val = a * g⁻¹ := by simp [t, hg, r]
  let f := fun g => (χ (t g)).toAdd
  have ht1 : t a = 1 := Subtype.ext ((ht a ha).trans (mul_inv_cancel a))
  refine ⟨f, by simp [f, ht1], ?_, ?_⟩
  · by_contra! hz
    have hl : H ≤ χ.ker.map H.subtype := by
      unfold H
      rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨t g, toAdd.injective (hz g hg), ht g hg⟩
    obtain ⟨x, hx⟩ := hc (ofAdd 1)
    obtain ⟨y, hy, he'⟩ := hl x.2
    have hxy : y = x := Subtype.ext he'
    have hu : χ x = 1 := hxy ▸ (show χ y = 1 from hy)
    rw [hx] at hu
    exact one_ne_zero (show (1 : ℤ) = 0 from congrArg toAdd hu)
  · intro δ hd
    filter_upwards [he (T.image t) δ hd] with i hi
    obtain ⟨S, U, b, hs', _, hu, hb⟩ := hi
    let V := U.image ((P.π i a)⁻¹ * ·)
    refine ⟨S, V, fun x => (b x).toAdd, fun y => (b (P.π i a * y)).toAdd, hs', ?_, ?_⟩
    · exact le_trans (Nat.cast_le.mpr Finset.card_image_le) hu
    intro g hg x hx
    obtain ⟨hm, hk⟩ := hb _ (Finset.mem_image_of_mem t hg) _ hx
    change P.π i (t g).val * x ∈ U at hm
    change b (P.π i (t g).val * x) = _ at hk
    rw [ht g hg, map_mul, map_inv, mul_assoc] at hm hk
    refine ⟨Finset.mem_image.mpr ⟨_, hm, inv_mul_cancel_left _ _⟩, ?_⟩
    dsimp only
    rw [hk, toAdd_mul, add_comm]

end B0194
