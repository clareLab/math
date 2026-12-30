module

public import B0192.Tree.Relator

public section

namespace B0192

universe u

variable {P G : Type u} [Group P] [Group G] {ι : Type*}

theorem normalClosure_transversal (K : Subgroup P) (w : P)
    (s : ι → P) (hs : ∀ g, ∃ i, g * (s i)⁻¹ ∈ K) (r : ι → K)
    (hr : ∀ i, (r i).val = s i * w * (s i)⁻¹) :
    (Subgroup.normalClosure (Set.range r)).map K.subtype = Subgroup.normalClosure {w} := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    change (r i).val ∈ Subgroup.normalClosure {w}
    rw [hr]
    exact Subgroup.Normal.conj_mem w
      (Subgroup.subset_normalClosure (Set.mem_singleton w)) _
  rw [Subgroup.normalClosure, Subgroup.normalClosure, Subgroup.closure_le]
  intro x hx
  obtain ⟨a, ha, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp ha
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  obtain ⟨i, hi⟩ := hs g
  let k : K := ⟨g * (s i)⁻¹, hi⟩
  refine ⟨k * r i * k⁻¹, Subgroup.subset_closure ?_, ?_⟩
  · exact Group.mem_conjugatesOfSet_iff.mpr ⟨_, ⟨i, rfl⟩, isConj_iff.mpr ⟨k, rfl⟩⟩
  change k.val * (r i).val * k.val⁻¹ = _
  rw [hr]
  simp [k, mul_assoc]

theorem ker_restriction_transversal (p : P →* G) (K : Subgroup P) (H : Subgroup G)
    (q : K →* H) (hq : ∀ x, (q x).val = p x.val)
    {w : P} (hp : p.ker = Subgroup.normalClosure {w})
    (s : ι → P) (hs : ∀ g, ∃ i, g * (s i)⁻¹ ∈ K) (r : ι → K)
    (hr : ∀ i, (r i).val = s i * w * (s i)⁻¹) :
    q.ker = Subgroup.normalClosure (Set.range r) := by
  have he := normalClosure_transversal K w s hs r hr
  apply Subgroup.map_injective K.subtype_injective
  rw [he, ← hp]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (hq x).symm.trans (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  rw [hp, ← he]
  apply Subgroup.map_mono
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i, rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  rw [hq, hr, map_mul, map_mul, map_inv]
  have hw : p w = 1 := by
    rw [← MonoidHom.mem_ker, hp]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  rw [hw, mul_one, mul_inv_cancel]
  rfl

theorem exists_character_kernel_map {D : Type*} [Group D]
    (p : P →* G) (hp : Function.Surjective p) (χ : P →* D) (ψ : G →* D)
    (he : ∀ x, ψ (p x) = χ x) :
    ∃ q : χ.ker →* ψ.ker, Function.Surjective q ∧ ∀ x, (q x).val = p x.val := by
  let q := (p.comp χ.ker.subtype).codRestrict ψ.ker (fun x =>
    MonoidHom.mem_ker.mpr ((he x.val).trans x.2))
  refine ⟨q, fun y => ?_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := hp y.val
  have h : χ x = 1 := by rw [← he, hx]; exact y.2
  exact ⟨⟨x, h⟩, Subtype.ext hx⟩

end B0192
