module

public import B0192.GraphRing.HNNAutomorphism

public section

namespace B0192

universe u

variable {ι A G D : Type u} [Group A] [Group G] [Group D]

theorem isLocallyIndicable_function (ι : Type*) (hd : IsLocallyIndicable D) :
    IsLocallyIndicable (ι → D) := by
  intro L hn hf
  have hex : ∃ f ∈ L, ∃ i, f i ≠ 1 := by
    by_contra! h
    exact hn ((Subgroup.eq_bot_iff_forall L).mpr fun g hg => funext (h g hg))
  obtain ⟨f, hL, i, hi⟩ := hex
  let e : (ι → D) →* D := MonoidHom.mk' (fun g => g i) (fun _ _ => rfl)
  let _ : IsMulFG L := hf
  have he : (L.map e).FG := IsMulFG.of_surjective _ (e.subgroupMap_surjective L)
  have hc : L.map e ≠ ⊥ := by
    intro hh
    have hm : f i ∈ L.map e := ⟨f, hL, rfl⟩
    rw [hh, Subgroup.mem_bot] at hm
    exact hi hm
  obtain ⟨χ, hχ⟩ := hd _ hc he
  exact ⟨χ.comp (e.subgroupMap L), hχ.comp (e.subgroupMap_surjective L)⟩

namespace IsHNN

variable {l : A →* G} {t : G} {R : A → A → Prop} (h : IsHNN l t R)

include h

theorem locallyIndicable_of_representation (hd : IsLocallyIndicable D)
    (s : Equiv.Perm ι) (c : ι → A →* D)
    (hi : ∀ a b, (∀ i, c i a = c i b) → a = b)
    (hc : ∀ i a b, R a b → c i a = c (s i) b) :
    Function.Injective l ∧ IsLocallyIndicable G := by
  let j : A →* (ι → D) := MonoidHom.mk' (fun a i => c i a)
    (fun x y => funext fun i => map_mul (c i) x y)
  let σ : MulAut (ι → D) :=
    { toFun := fun f i => f (s i)
      invFun := fun f i => f (s.symm i)
      left_inv := fun f => funext fun i => by simp
      right_inv := fun f => funext fun i => by simp
      map_mul' := fun _ _ => rfl }
  exact h.locallyIndicable_of_automorphism j (fun a b he => hi a b (congrFun he))
    (isLocallyIndicable_function ι hd) σ (fun a b hab => funext fun i => hc i a b hab)

theorem hereditarily_embeddable_of_representation
    (ha : IsHereditarilyHughesFreeEmbeddable A) (hd : IsLocallyIndicable D)
    (s : Equiv.Perm ι) (c : ι → A →* D)
    (hi : ∀ a b, (∀ i, c i a = c i b) → a = b)
    (hc : ∀ i a b, R a b → c i a = c (s i) b) :
    IsHereditarilyHughesFreeEmbeddable G := by
  obtain ⟨hl, hg⟩ := h.locallyIndicable_of_representation hd s c hi hc
  exact h.hereditarily_embeddable hl ha hg

end IsHNN

end B0192
