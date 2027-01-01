module

public import B0205.Permutation.WindowCover
public import B0194.Rank.AbelianWindow
public import B0194.Rank.RegularTwist

@[expose] public noncomputable section

namespace B0205

open B0194 Module MonoidAlgebra
open scoped Classical

variable {E H Y B C : Type*} [DivisionRing E] [Group H] [MulAction H Y] [Fintype Y]
  [Group B] [Fintype B] [Group C] [Fintype C]

theorem card_filter_mul_inv_mem (S : Finset B) (z : B) :
    (Finset.univ.filter fun b => z * b⁻¹ ∈ S).card = S.card := by
  refine Finset.card_nbij' (fun b => z * b⁻¹) (fun c => c⁻¹ * z) ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp_all [mul_assoc]

omit [Fintype Y] in
theorem permArray_ne_zero {m n : ℕ} {A : Mat (MonoidAlgebra E H) m n} {i : Fin m} {j : Fin n}
    {x y : Y} (h : permArray A (i, x) (j, y) ≠ 0) :
    ∃ g ∈ (A i j).coeff.support, g • y = x := by
  by_contra hc
  push Not at hc
  apply h
  exact Finset.sum_eq_zero fun g hg => by simp [hc g hg]

omit [Fintype B] in
theorem hasLocalHeight_mono {p : H →* B} {χ : H →* Multiplicative ℤ} {F F' : Finset H} {δ : ℝ}
    (h : HasLocalHeight p χ F δ) (hF : F' ⊆ F) : HasLocalHeight p χ F' δ := by
  obtain ⟨S, U, b, hn, hsu, hu, hb⟩ := h
  exact ⟨S, U, b, hn, hsu, hu, fun g hg => hb g (hF hg)⟩

theorem twist_permRank_le [Nonempty Y] {m n : ℕ} (A : Mat (MonoidAlgebra E H) m n)
    (p : H →* B) (χ : H →* Multiplicative ℤ) (t : Multiplicative ℤ →* C) {δ : ℝ}
    (hh : HasLocalHeight p χ (inverseSupport A) δ) (Y₀ : Finset Y)
    (hY : ∀ h : H, ∀ y ∈ Y₀, h • y ∈ Y₀) (θ : Y → B)
    (hθ : ∀ h : H, ∀ y ∈ Y₀, θ (h • y) = p h * θ y) :
    |@permRank E H (Y × C) _ _ (twistAction χ t) _ m n A - permRank Y A| ≤
      δ * n + m * ((Fintype.card Y - Y₀.card : ℕ) : ℝ) / Fintype.card Y := by
  obtain ⟨S, U, β, hn, hsu, hu, hb⟩ := hh
  let := twistAction (Y := Y) χ t
  let Sw : B → Finset Y := fun b => Y₀.filter fun y => θ y * b⁻¹ ∈ S
  let Uw : B → Finset Y := fun b => Y₀.filter fun y => θ y * b⁻¹ ∈ U
  let γ : B → Y → C := fun b y => t (β (θ y * b⁻¹))
  have key (i j g) (hg : g ∈ (A i j).coeff.support) (b : B) (x : Y) (hx : x ∈ Sw b) (y : Y)
      (hy : g • y = x) : y ∈ Uw b ∧ γ b y = (t (χ g))⁻¹ * γ b x := by
    obtain ⟨hx0, hxS⟩ := Finset.mem_filter.mp hx
    have hm : g⁻¹ ∈ inverseSupport A := Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem Inv.inv hg⟩
    obtain ⟨h₁, h₂⟩ := hb _ hm _ hxS
    have hyx : y = g⁻¹ • x := by rw [← hy, inv_smul_smul]
    have hθy : θ y * b⁻¹ = p g⁻¹ * (θ x * b⁻¹) := by rw [hyx, hθ _ _ hx0, mul_assoc]
    refine ⟨Finset.mem_filter.mpr ⟨by rw [hyx]; exact hY _ _ hx0, by rw [hθy]; exact h₁⟩, ?_⟩
    change t (β (θ y * b⁻¹)) = (t (χ g))⁻¹ * t (β (θ x * b⁻¹))
    rw [hθy, h₂, map_mul, map_inv, map_inv]
  have hs' : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have hsu' : (S.card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card hsu
  have hδ : 0 ≤ δ := by nlinarith
  have h := twist_comparison (M := permArray (X := Y) A)
    (N := @permArray E H (Y × C) _ _ (twistAction χ t) m n A) Sw Uw Y₀ᶜ S.card U.card γ
    hn.card_pos hδ hu
    (fun y hy => by
      have hy0 : y ∈ Y₀ := by simpa using hy
      convert card_filter_mul_inv_mem S (θ y) using 2
      ext b
      simp [Sw, hy0])
    (fun y hy b h => (Finset.mem_compl.mp hy) (Finset.mem_filter.mp h).1)
    (fun y hy => by
      have hy0 : y ∈ Y₀ := by simpa using hy
      convert card_filter_mul_inv_mem U (θ y) using 2
      ext b
      simp [Uw, hy0])
    (fun y hy b h => (Finset.mem_compl.mp hy) (Finset.mem_filter.mp h).1)
    (fun b i j x y hx hy => by
      by_contra hne
      obtain ⟨g, hg, hgy⟩ := permArray_ne_zero hne
      exact hy (key i j g hg b x hx y hgy).1)
    (fun b i x hx c => by
      funext ⟨j, y, d⟩
      rw [twistArray_apply]
      simp only [singleRow, LinearMap.coe_mk, AddHom.coe_mk, permArray, Finsupp.sum]
      have cond (g) (hg : g ∈ (A i j).coeff.support) (hgy : g • y = x) :
          t (χ g) * d = c ↔ (γ b y)⁻¹ * d = (γ b x)⁻¹ * c := by
        rw [(key i j g hg b x hx y hgy).2, mul_inv_rev, inv_inv, mul_assoc]
        exact (mul_right_inj _).symm
      split_ifs with hP
      · refine Finset.sum_congr rfl fun g hg => ?_
        by_cases hgy : g • y = x
        · simp [hgy, (cond g hg hgy).mpr hP]
        · simp [hgy]
      · refine Finset.sum_eq_zero fun g hg => ?_
        by_cases hgy : g • y = x
        · have hc : ¬ t (χ g) * d = c := fun h => hP ((cond g hg hgy).mp h)
          simp [hgy, hc]
        · simp [hgy])
  rw [Finset.card_compl, Fintype.card_fin, Fintype.card_fin] at h
  unfold permRank
  rw [Fintype.card_prod, Nat.cast_mul]
  exact h

end B0205
