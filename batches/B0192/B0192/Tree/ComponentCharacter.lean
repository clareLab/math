module

public import B0192.LocallyIndicable.CharacterDependence
public import B0192.Tree.ComponentRetraction
public import B0192.Tree.EquivariantPotential

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}

theorem componentStabilizer_conjugate (x y v o : T.V) (a : G)
    (ha : (T.edgeComplement x y).Reachable (a • o) v)
    (k : G) (hk : k ∈ T.componentStabilizer x y v) :
    a⁻¹ * k * a ∈ T.componentStabilizer x y o := by
  let _ := T.componentAction x y
  let c := (T.edgeComplement x y).connectedComponentMk
  have he : a • c o = c v := ConnectedComponent.sound ha
  change k • c v = c v at hk
  change (a⁻¹ * k * a) • c o = c o
  rw [mul_smul, he, mul_smul, hk, ← he, inv_smul_smul]

theorem exists_component_character (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1)
    (R : Set G) (hr : ∀ k ∈ R, ∃ v, k ∈ T.componentStabilizer x y v)
    (o : T.V) (hn : ¬ DetectsCharacters
      ((T.componentStabilizer x y o).subtype ⁻¹' Group.conjugatesOfSet R)) :
    ∃ χ : G →* Multiplicative ℤ, (∀ k ∈ R, χ k = 1) ∧
      (∃ k ∈ T.componentStabilizer x y o, χ k ≠ 1) ∧
      ∀ v, (¬ ∃ g : G, (T.edgeComplement x y).Reachable (g • o) v) →
        T.componentStabilizer x y v ≤ χ.ker := by
  unfold DetectsCharacters at hn
  push Not at hn
  obtain ⟨ψ, hp, t, ht'⟩ := hn
  obtain ⟨r, he, hz⟩ := exists_component_retraction (T := T) h ht o
  let χ := ψ.comp r
  have hc (v) (hv : ¬ ∃ g : G, (T.edgeComplement x y).Reachable (g • o) v) :
      T.componentStabilizer x y v ≤ χ.ker := by
    intro k hk
    rw [MonoidHom.mem_ker, show χ k = ψ (r k) from rfl, MonoidHom.mem_ker.mp (hz v hv hk),
      map_one]
  refine ⟨χ, ?_, ⟨t.val, t.2, by rw [MonoidHom.comp_apply, he]; exact ht'⟩, hc⟩
  intro k hk
  obtain ⟨v, hv⟩ := hr k hk
  by_cases ha : ∃ a : G, (T.edgeComplement x y).Reachable (a • o) v
  · obtain ⟨a, ha⟩ := ha
    let z : T.componentStabilizer x y o :=
      ⟨_, componentStabilizer_conjugate (T := T) x y v o a ha k hv⟩
    have hh : ψ z = 1 := hp z (Group.mem_conjugatesOfSet_iff.mpr
      ⟨k, hk, isConj_iff.mpr ⟨a⁻¹, by rw [inv_inv]; rfl⟩⟩)
    have hu : χ z.val = 1 := by rw [MonoidHom.comp_apply, he, hh]
    change χ (a⁻¹ * k * a) = 1 at hu
    rwa [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul] at hu
  exact hc v ha hv

theorem exists_edge_character (h : T.graph.Adj x y)
    (hn : ∃ a : G, (T.edgeComplement x y).Reachable (a • x) y) :
    ∃ χ : G →* Multiplicative ℤ, (∃ g, χ g ≠ 1) ∧
      ∀ v, T.componentStabilizer x y v ≤ χ.ker := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨p, hp, hz, he⟩ :=
    exists_edge_potential T (MonoidHom.id G) (1 : G →* ℤˣ) h 1 (by simp)
  have hc (g : G) (v : T.V) : p (g • x) - p x = p (g • v) - p v := by
    simpa using he g x v
  have hd {v w} (hw : (T.edgeComplement x y).Reachable v w) : p v = p w :=
    T.edgeComplement_const x y p (fun b c hb => hz b c hb.1 hb.2.1 hb.2.2) hw
  let χ : G →* Multiplicative ℤ := MonoidHom.mk'
    (fun g : G => Multiplicative.ofAdd (p (g • x) - p x)) (by
      intro g k
      rw [mul_smul, ← ofAdd_add, hc g (k • x), sub_add_sub_cancel])
  refine ⟨χ, ⟨a, ?_⟩, ?_⟩
  · intro hh
    have hh' : p (a • x) - p x = 0 := ofAdd_eq_one.mp hh
    rw [hd ha, sub_eq_zero] at hh'
    rw [hh', sub_self] at hp
    exact zero_ne_one hp
  intro v g hg
  change Multiplicative.ofAdd (p (g • x) - p x) = 1
  rw [ofAdd_eq_one, hc g v, hd ((T.mem_componentStabilizer x y v g).mp hg), sub_self]

end B0192.TreeAction
