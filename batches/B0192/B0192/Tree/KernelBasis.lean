module

public import B0192.Tree.VertexRelation

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P G : Type u} {I : Type*} [Group P] [Group G] (T : TreeAction P) (q : P →* G)
  (w : I → P) (v : I → T.V)

theorem exists_stabilizer_generators (b : ∀ i, VertexRelation T q (v i) (w i))
    (hv : ∀ i j (a : P), a • v i = v j → i = j)
    (ht : ∀ x : T.V, (∀ i (a : P), a • v i ≠ x) →
      ∀ k : q.ker, k.val • x = x → k = 1)
    (c : I → G → P)
    (z : ∀ i, G → (stabilizer P (v i)).map q → G)
    (hz : ∀ i g h, c i g • v i = c i h • v i → ∃ d, z i g d = h)
    (f : FreeGroup (I × G) →* q.ker)
    (hf : ∀ i g d, (f (FreeGroup.of (i, z i g d))).val =
      c i g * (b i).basis (FreeGroup.of d) * (c i g)⁻¹)
    (x : T.V) :
    (∀ i (a : P), a • v i = x → c i (q a) • v i = x) →
    ∃ B : Subgroup (FreeGroup (I × G)),
      B.map f = (stabilizer P x).comap q.ker.subtype ∧
      (∀ y ∈ B, f y = 1 → y = 1) ∧
      ∀ i g, c i g • v i = x → FreeGroup.of (i, g) ∈ B := by
  intro hc
  by_cases hx : ∃ i g, c i g • v i = x
  · obtain ⟨i, g, rfl⟩ := hx
    let m := FreeGroup.map (fun d => (i, z i g d))
    let l := (MulAut.conj (c i g)).toMonoidHom.comp (b i).basis
    have he : q.ker.subtype.comp (f.comp m) = l := by
      apply FreeGroup.ext_hom
      intro d
      change (f (FreeGroup.map _ (FreeGroup.of d))).val = _
      rw [FreeGroup.map.of]
      exact hf i g d
    refine ⟨m.range, ?_, ?_, ?_⟩
    · ext k
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        have hm : (f (m y)).val ∈ l.range := ⟨y, (DFunLike.congr_fun he y).symm⟩
        rw [show l.range = _ from (b i).conjugate_range (c i g)] at hm
        exact hm.2
      intro hk
      have hm : k.val ∈ l.range := by
        rw [show l.range = _ from (b i).conjugate_range (c i g)]
        exact ⟨k.2, hk⟩
      obtain ⟨y, hy⟩ := hm
      exact ⟨m y, ⟨y, rfl⟩, Subtype.ext ((DFunLike.congr_fun he y).trans hy)⟩
    · rintro _ ⟨y, rfl⟩ hy
      have hi : Function.Injective l :=
        (MulAut.conj (c i g)).injective.comp (b i).injective
      have h : l y = l 1 := by
        rw [map_one, ← he, MonoidHom.comp_apply, MonoidHom.comp_apply, hy, map_one]
      rw [hi h, map_one]
    intro j h hh
    have hj : j = i := hv j i ((c i g)⁻¹ * c j h) (by rw [mul_smul, hh, inv_smul_smul])
    subst j
    obtain ⟨d, rfl⟩ := hz i g h hh.symm
    exact ⟨FreeGroup.of d, FreeGroup.map.of⟩
  refine ⟨⊥, ?_, fun _ h _ => Subgroup.mem_bot.mp h, fun i g h => (hx ⟨i, g, h⟩).elim⟩
  rw [Subgroup.map_bot]
  refine le_antisymm bot_le fun k hk => Subgroup.mem_bot.mpr (ht x ?_ k hk)
  intro i a ha
  exact hx ⟨i, q a, hc i a ha⟩

end B0192.TreeAction
