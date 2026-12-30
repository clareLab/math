module

public import B0192.LocallyIndicable.CharacterKernel
public import B0192.LocallyIndicable.Basic
public import B0192.GraphRing.VirtualCharacter

public section

namespace B0192

universe u

variable {P G : Type u} [Group P] [Group G]

theorem exists_fg_preimage (p : P →* G) (hp : Function.Surjective p)
    (L : Subgroup G) (hl : L.FG) : ∃ T : Subgroup P, T.FG ∧ T.map p = L := by
  obtain ⟨S, he, hf⟩ := (Subgroup.fg_iff L).mp hl
  choose v hv using hp
  refine ⟨Subgroup.closure (v '' S), (Subgroup.fg_iff _).mpr ⟨_, rfl, hf.image v⟩, ?_⟩
  rw [MonoidHom.map_closure, Set.image_image]
  simpa [hv] using he

theorem finite_relations_for_characters (p : P →* G) (R : Set P)
    (hk : p.ker = Subgroup.closure R) (T : Subgroup P) (ht : T.FG) :
    ∃ F : Finset P, (F : Set P) ⊆ R ∧
      ∀ χ : T →* Multiplicative ℤ,
        (∀ x : T, x.val ∈ Subgroup.closure (F : Set P) → χ x = 1) →
        (p.subgroupMap T).ker ≤ χ.ker := by
  classical
  let _ : IsMulFG T := ht
  obtain ⟨S, hs, hc⟩ := exists_finite_character_test (p.subgroupMap T).ker
  have he (x : S) : x.val.val ∈ Subgroup.closure R := by
    rw [← hk, MonoidHom.mem_ker]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp (hs x.2))
  choose f hf hg using fun x : S => exists_finset_subset_of_mem_closure (he x)
  let F := Finset.univ.biUnion f
  refine ⟨F, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, hh⟩ := Finset.mem_biUnion.mp hy
    exact hf x hh
  intro χ hχ
  apply hc
  intro x hx
  apply hχ
  let y : S := ⟨x, hx⟩
  have hm : (f y : Set P) ⊆ (F : Set P) := fun _ h =>
    Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, h⟩
  exact Subgroup.closure_mono hm (hg y)

theorem isLocallyIndicable_iff_finite_relations (p : P →* G) (hp : Function.Surjective p)
    (R : Set P) (hk : p.ker = Subgroup.closure R) :
    IsLocallyIndicable G ↔
      ∀ T : Subgroup P, T.FG → ¬ T ≤ p.ker → ∀ F : Finset P, (F : Set P) ⊆ R →
        (F : Set P) ⊆ T → ∃ χ : T →* Multiplicative ℤ, Function.Surjective χ ∧
          ∀ x : T, x.val ∈ F → χ x = 1 := by
  classical
  constructor
  · intro h T ht hn F hf _
    have hne : T.map p ≠ ⊥ := by
      intro he
      apply hn
      intro x hx
      have hh : p x ∈ T.map p := ⟨x, hx, rfl⟩
      rw [he, Subgroup.mem_bot] at hh
      exact hh
    let _ : IsMulFG T := ht
    obtain ⟨χ, hs⟩ := h _ hne
      (IsMulFG.of_surjective (p.subgroupMap T) (p.subgroupMap_surjective T))
    refine ⟨χ.comp (p.subgroupMap T), hs.comp (p.subgroupMap_surjective T), ?_⟩
    intro x hx
    have hh : p (x.val) = 1 := by
      rw [← MonoidHom.mem_ker, hk]
      exact Subgroup.subset_closure (hf hx)
    rw [MonoidHom.comp_apply, show p.subgroupMap T x = 1 from Subtype.ext hh, map_one]
  intro h L hn hl
  obtain ⟨T, ht, rfl⟩ := exists_fg_preimage p hp L hl
  obtain ⟨F, hf, he⟩ := finite_relations_for_characters p R hk T ht
  let U := T ⊔ Subgroup.closure (F : Set P)
  have hu : U.FG := ht.sup ((Subgroup.fg_iff _).mpr ⟨_, rfl, F.finite_toSet⟩)
  have hi : T ≤ U := le_sup_left
  have hj : Subgroup.closure (F : Set P) ≤ U := le_sup_right
  have hne : ¬ U ≤ p.ker := by
    intro hh
    apply hn
    apply (Subgroup.eq_bot_iff_forall _).mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hh (hi hx)
  obtain ⟨χ, hs, hz⟩ := h U hu hne F hf (fun _ hx => hj (Subgroup.subset_closure hx))
  let ψ := χ.comp (Subgroup.inclusion hi)
  have hc : Subgroup.closure (F : Set P) ≤ χ.ker.map U.subtype := by
    rw [Subgroup.closure_le]
    intro x hx
    exact ⟨⟨x, hj (Subgroup.subset_closure hx)⟩, MonoidHom.mem_ker.mpr (hz _ hx), rfl⟩
  have ht' : (p.subgroupMap T).ker ≤ ψ.ker := by
    apply he
    intro x hx
    obtain ⟨y, hy, hy'⟩ := hc hx
    have heq : y = Subgroup.inclusion hi x := Subtype.ext hy'
    change χ (Subgroup.inclusion hi x) = 1
    rw [← heq]
    exact MonoidHom.mem_ker.mp hy
  have hm : ∃ x, ψ x ≠ 1 := by
    by_contra! hh
    have hle : U ≤ χ.ker.map U.subtype :=
      sup_le (fun x hx => ⟨Subgroup.inclusion hi ⟨x, hx⟩,
        MonoidHom.mem_ker.mpr (hh ⟨x, hx⟩), rfl⟩) hc
    obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd 1)
    obtain ⟨y, hy, heq⟩ := hle x.2
    have he' : y = x := Subtype.ext heq
    subst y
    exact one_ne_zero (ofAdd_eq_one.mp (hx.symm.trans (MonoidHom.mem_ker.mp hy)))
  obtain ⟨x, hx⟩ := hm
  let f := p.subgroupMap T
  have hf' := p.subgroupMap_surjective T
  let g := f.liftOfSurjective hf' ⟨ψ, ht'⟩
  have hg : g (f x) = ψ x :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf') ⟨ψ, ht'⟩ x
  obtain ⟨α, ha, _⟩ := exists_surjective_same_kernel g (f x) (hg ▸ hx)
  exact ⟨α, ha⟩

end B0192
