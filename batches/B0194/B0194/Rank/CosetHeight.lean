module

public import B0194.Rank.AbelianWindow

@[expose] public noncomputable section

namespace B0194

open Filter
open scoped Classical

variable {G H Q B : Type*} [Group G] [Group H] [Group Q] [Group B]

def cosetCoordinate (K : Subgroup Q) (x : Q) : K :=
  ⟨x * (Quotient.out ((x⁻¹ : Q) : Q ⧸ K)), by
    have h := QuotientGroup.eq.mp (Quotient.out_eq' ((x⁻¹ : Q) : Q ⧸ K)).symm
    simpa using h⟩

theorem cosetCoordinate_mul (K : Subgroup Q) (g : K) (x : Q) :
    cosetCoordinate K (g.val * x) = g * cosetCoordinate K x := by
  have he : (((g.val * x)⁻¹ : Q) : Q ⧸ K) = ((x⁻¹ : Q) : Q ⧸ K) := by
    apply QuotientGroup.eq.mpr
    simp [mul_assoc]
  apply Subtype.ext
  change g.val * x * Quotient.out (((g.val * x)⁻¹ : Q) : Q ⧸ K) = _
  rw [he, mul_assoc]
  rfl

variable [Fintype Q] (f : H →* Q) (p : H →* B) (hp : Function.Surjective p)
  (r : Q → B) (hr : ∀ g x, r (f g * x) = p g * r x)

def levelSet (r : Q → B) (S : Finset B) := Finset.univ.filter fun x => r x ∈ S

include hp hr in
theorem levelSet_card (S : Finset B) :
    (levelSet r S).card = S.card * (levelSet r {r 1}).card := by
  let V := fun b : B => levelSet r {b}
  have he (b : B) : (V b).card = (V (r 1)).card := by
    obtain ⟨g, hg⟩ := hp (r 1 * b⁻¹)
    refine Finset.card_bij (fun x _ => f g * x) ?_ ?_ ?_
    · intro x hx
      simp only [V, levelSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx ⊢
      rw [hr, hx, hg, inv_mul_cancel_right]
    · exact fun _ _ _ _ h => mul_left_cancel h
    · intro x hx
      refine ⟨f g⁻¹ * x, ?_, by simp⟩
      simp only [V, levelSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx ⊢
      rw [hr, hx, map_inv, hg]
      simp [mul_assoc]
  have hu : levelSet r S = S.biUnion V := by
    ext x
    simp [V, levelSet]
  have hd : (↑S : Set B).PairwiseDisjoint V := by
    intro b _ c _ h
    exact Finset.disjoint_left.mpr fun x hx hx' => h (by
      simp [V, levelSet] at hx hx'
      exact hx.symm.trans hx')
  rw [hu, Finset.card_biUnion hd]
  rw [Finset.sum_congr rfl fun b _ => he b, Finset.sum_const, smul_eq_mul]

include hp hr in
theorem HasLocalHeight.pullback {χ : H →* Multiplicative ℤ} {F : Finset H} {δ : ℝ}
    (h : HasLocalHeight p χ F δ) : HasLocalHeight f χ F δ := by
  obtain ⟨S, U, b, hn, hsu, hu, hb⟩ := h
  have hm (x : Q) (T : Finset B) : x ∈ levelSet r T ↔ r x ∈ T := by simp [levelSet]
  refine ⟨levelSet r S, levelSet r U, b ∘ r, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hn
    obtain ⟨g, hg⟩ := hp (y * (r 1)⁻¹)
    exact ⟨f g * 1, (hm _ _).mpr (by rw [hr, hg, inv_mul_cancel_right]; exact hy)⟩
  · exact fun x hx => (hm _ _).mpr (hsu ((hm _ _).mp hx))
  · rw [levelSet_card f p hp r hr U, levelSet_card f p hp r hr S, Nat.cast_mul,
      Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  · intro g hg x hx
    rw [hm, Function.comp_apply, hr]
    exact hb g hg (r x) ((hm _ _).mp hx)

universe u

theorem FiniteQuotientFamily.exists_height {G I : Type u} [Group G]
    (P : FiniteQuotientFamily G I) {ω : Ultrafilter I} (H : Subgroup G) (hg : H.FG)
    (h : Tendsto (fun i => Nat.card (Group.Abelianization (H.map (P.π i)))) ω atTop) :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
      ∀ (F : Finset H) (δ : ℝ), 0 < δ → ∀ᶠ i in (ω : Filter I),
        HasLocalHeight ((P.π i).comp H.subtype) χ F δ := by
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
  let K := fun i => H.map (P.π i)
  let a := fun i => (P.π i).subgroupMap H
  let b := fun i => (Group.Abelianization.of : K i →* Group.Abelianization (K i))
  let p := fun i => (b i).comp (a i)
  have hp (i : I) : Function.Surjective (p i) :=
    (Group.Abelianization.surjective_of _).comp ((P.π i).subgroupMap_surjective H)
  have : ∀ i, Finite (Group.Abelianization (K i)) := fun i =>
    Finite.of_surjective _ (Group.Abelianization.surjective_of (K i))
  obtain ⟨χ, hc, he⟩ := exists_local_height p hp ω h
  refine ⟨χ, hc, fun F δ hd => ?_⟩
  filter_upwards [he F δ hd] with i hi
  let r := fun x => b i (cosetCoordinate (K i) x)
  refine HasLocalHeight.pullback _ (p i) (hp i) r ?_ hi
  intro g x
  change b i (cosetCoordinate (K i) ((a i g).val * x)) = _
  rw [cosetCoordinate_mul, map_mul]
  rfl

end B0194
