module

public import B0192.LocallyIndicable.CharacterExtension
public import B0192.LocallyIndicable.FiniteRelations

public section

namespace B0192

universe u

variable {P G : Type u} [Group P] [Group G]

theorem isLocallyIndicable_iff_submonoid_characters (p : P →* G) (hp : Function.Surjective p)
    (R : Set P) (hk : p.ker = Subgroup.closure R) :
    IsLocallyIndicable G ↔
      ∀ T : Subgroup P, T.FG → ¬ T ≤ p.ker → ∀ F : Finset P, (F : Set P) ⊆ R →
        (F : Set P) ⊆ T → ∃ Y : Finset P, ∀ (H : Subgroup P) (C : Submonoid P),
          T ≤ H → H.FG → H = invertibleElements C → (∀ y ∈ Y, y ∈ C ∨ y⁻¹ ∈ C) →
          H = T ⊔ Subgroup.closure ((Y : Set P) ∩ H) →
          ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
            ∀ x : H, x.val ∈ F → χ x = 1 := by
  rw [isLocallyIndicable_iff_finite_relations p hp R hk]
  constructor
  · intro h T _ hn F hf ht
    refine ⟨∅, ?_⟩
    intro H _ hi hH _ _ _
    exact h H hH (fun he => hn (hi.trans he)) F hf (fun _ hx => hi (ht hx))
  intro h T ht hn F hf hi
  obtain ⟨Y, hy⟩ := h T ht hn F hf hi
  obtain ⟨H, C, hl, hH, hc, he, hj, hz⟩ := exists_fg_subgroup_of_characters T ht Y
  obtain ⟨χ, hs, hχ⟩ := hy H C hl hH hc he hj
  let ψ := χ.comp (Subgroup.inclusion hl)
  have hh : ∃ t, ψ t ≠ 1 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd 1)
    have h1 := hz χ (fun y hy => h ⟨y.val, hy⟩) x
    exact one_ne_zero (ofAdd_eq_one.mp (hx.symm.trans h1))
  obtain ⟨t, hne⟩ := hh
  obtain ⟨α, ha, hα⟩ := exists_surjective_same_kernel ψ t hne
  exact ⟨α, ha, fun x hx => (hα x).mp (hχ (Subgroup.inclusion hl x) hx)⟩

theorem isLocallyIndicable_iff_finite_conjugates (p : P →* G) (hp : Function.Surjective p)
    (w : P) (hk : p.ker = Subgroup.normalClosure {w}) :
    IsLocallyIndicable G ↔
      ∀ T : Subgroup P, T.FG → ¬ T ≤ p.ker → ∀ A : Finset P,
        (∀ a ∈ A, a * w * a⁻¹ ∈ T) → ∃ Y : Finset P,
        ∀ (H : Subgroup P) (C : Submonoid P), T ≤ H → H.FG →
          H = invertibleElements C → (∀ y ∈ Y, y ∈ C ∨ y⁻¹ ∈ C) →
          H = T ⊔ Subgroup.closure ((Y : Set P) ∩ H) →
          ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
            ∀ x : H, ∀ a ∈ A, x.val = a * w * a⁻¹ → χ x = 1 := by
  classical
  rw [isLocallyIndicable_iff_submonoid_characters p hp (Group.conjugatesOfSet {w}) hk]
  constructor
  · intro h T ht hn A ha
    let F := A.image fun a => a * w * a⁻¹
    have hf : (F : Set P) ⊆ Group.conjugatesOfSet {w} := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact Group.mem_conjugatesOfSet_iff.mpr ⟨w, rfl, isConj_iff.mpr ⟨a, rfl⟩⟩
    have hi : (F : Set P) ⊆ T := by
      intro y hy
      obtain ⟨a, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ha a hx
    obtain ⟨Y, hy⟩ := h T ht hn F hf hi
    refine ⟨Y, ?_⟩
    intro H C hl hH hc he hj
    obtain ⟨χ, hs, hχ⟩ := hy H C hl hH hc he hj
    exact ⟨χ, hs, fun x a hx ha => hχ x (Finset.mem_image.mpr ⟨a, hx, ha.symm⟩)⟩
  intro h T ht hn F hf hi
  have he (x : F) : ∃ a : P, a * w * a⁻¹ = x.val := by
    obtain ⟨y, hy, hx⟩ := Group.mem_conjugatesOfSet_iff.mp (hf x.2)
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact isConj_iff.mp hx
  choose v hv using he
  let A := Finset.univ.image v
  have ha (a : P) (h : a ∈ A) : a * w * a⁻¹ ∈ T := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    rw [hv]
    exact hi x.2
  obtain ⟨Y, hy⟩ := h T ht hn A ha
  refine ⟨Y, ?_⟩
  intro H C hl hH hc he hj
  obtain ⟨χ, hs, hχ⟩ := hy H C hl hH hc he hj
  refine ⟨χ, hs, fun x hx => ?_⟩
  let y : F := ⟨x.val, hx⟩
  exact hχ x (v y) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hv y).symm

end B0192
