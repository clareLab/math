module

public import B0192.Tree.CyclicFactors

public section

namespace B0192

universe u

variable {ι P G : Type u} [Group P] [Group G] {Q : Type} [Group Q]

theorem lift_of_power_relation {w : P} {n : ℕ} (p : P →* G)
    (hp : p.ker = Subgroup.normalClosure {w ^ n})
    (e : FreeGroup ι ≃* Subgroup.normalClosure {w})
    (he : ∀ g : P, ∃ (i : ι) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val)
    {H : Type u} [Group H] (v : ι → H) (hv : ∀ i, v i ^ n = 1) :
    let f := p.comp (Subgroup.normalClosure {w}).subtype
    ∃ t : f.range →* H, ∀ i, t (f.rangeRestrict (e (FreeGroup.of i))) = v i := by
  let N := Subgroup.normalClosure {w}
  let f := p.comp N.subtype
  let b := (FreeGroup.lift v).comp e.symm.toMonoidHom
  have hb (i : ι) : b (e (FreeGroup.of i)) = v i := by
    change FreeGroup.lift v (e.symm (e (FreeGroup.of i))) = v i
    rw [e.symm_apply_apply, FreeGroup.lift_apply_of]
  have hk : p.ker ≤ b.ker.map N.subtype := by
    rw [hp]
    apply (Subgroup.closure_le _).mpr
    intro y hy
    obtain ⟨z, hz, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain rfl : z = w ^ n := hz
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    obtain ⟨i, x, hx⟩ := he g
    refine ⟨(x * e (FreeGroup.of i) * x⁻¹) ^ n, ?_, ?_⟩
    · change b ((x * e (FreeGroup.of i) * x⁻¹) ^ n) = 1
      rw [map_pow, map_mul, map_mul, map_inv, hb, conj_pow,
        hv, mul_one, mul_inv_cancel]
    · change ((x * e (FreeGroup.of i) * x⁻¹).val ^ n) = _
      rw [← hx, conj_pow]
  have h : f.rangeRestrict.ker ≤ b.ker := by
    intro x hx
    have hh : x.val ∈ p.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    obtain ⟨z, hz, heq⟩ := hk hh
    exact (show z = x from Subtype.ext heq) ▸ hz
  let t := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨b, h⟩
  refine ⟨t, fun i => ?_⟩
  exact (f.rangeRestrict.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv f.rangeRestrict_surjective) ⟨b, h⟩ _).trans (hb i)

theorem orderOf_map_of_isConj {L : Type*} [Group L] {x y : P}
    (t : P →* L) (h : IsConj x y) : orderOf (t y) = orderOf (t x) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  rw [map_mul, map_mul, map_inv]
  exact orderOf_injective (MulAut.conj (t g)).toMonoidHom (MulAut.conj _).injective _

theorem exists_embedding_power_relation_kernel {w : P} {n : ℕ} (p : P →* G)
    (hp : p.ker = Subgroup.normalClosure {w ^ n})
    (e : FreeGroup ι ≃* Subgroup.normalClosure {w})
    (h₁ : ∀ i, IsConj w (e (FreeGroup.of i)).val)
    (h₂ : ∀ g : P, ∃ (i : ι) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val)
    (q : G →* Q) (hq : orderOf (q (p w)) = n) :
    let f := p.comp (Subgroup.normalClosure {w}).subtype
    ∃ j : (q.comp f.range.subtype).ker →* FreeGroup (ι × Q), Function.Injective j := by
  let N := Subgroup.normalClosure {w}
  let f := p.comp N.subtype
  let a (i : ι) := f.rangeRestrict (e (FreeGroup.of i))
  let r := q.comp f.range.subtype
  have ho : orderOf (p w) = n := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← MonoidHom.mem_ker, hp]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    · exact hq ▸ orderOf_map_dvd q (p w)
  have ha (i : ι) : orderOf (a i) = n := by
    rw [← orderOf_injective f.range.subtype Subtype.coe_injective]
    exact (orderOf_map_of_isConj p (h₁ i)).trans ho
  have hh (i : ι) : orderOf (r (a i)) = orderOf (a i) :=
    (orderOf_map_of_isConj (q.comp p) (h₁ i)).trans (hq.trans (ha i).symm)
  apply exists_freeGroup_embedding_ker a r hh
  · have hl : FreeGroup.lift a = f.rangeRestrict.comp e.toMonoidHom :=
      FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
    rw [hl]
    exact f.rangeRestrict_surjective.comp e.surjective
  · intro H _ v hv
    exact lift_of_power_relation p hp e h₂ v (fun i => (ha i) ▸ hv i)

end B0192
