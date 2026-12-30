module

public import B0192.GraphRing.CyclicCoverBasis

public section

namespace B0192

open MulAction

universe u

variable {A P G : Type u} [Group A] [Group P] [Group G]

theorem HasCohenLyndonBasis.vertexRelation {w : A} (h : HasCohenLyndonBasis w)
    (T : TreeAction P) (q : P →* G) (v : T.V) (a : A →* P) (ha : Function.Injective a)
    (hr : a.range = stabilizer P v) (hk : (q.comp a).ker = Subgroup.normalClosure {w}) :
    Nonempty (T.VertexRelation q v (a w)) := by
  let D := (stabilizer P v).map q
  let p := (q.comp a).codRestrict D (fun x => ⟨a x, by rw [← hr]; exact ⟨x, rfl⟩, rfl⟩)
  have hp : Function.Surjective p := by
    rintro ⟨d, y, hy, hq⟩
    rw [← hr] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, Subtype.ext hq⟩
  let N := Subgroup.normalClosure {w}
  have he : p.ker = N := by
    change p.ker = Subgroup.normalClosure {w}
    rw [← hk]
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let e := (QuotientGroup.quotientMulEquivOfEq he.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp)
  obtain ⟨s, b, hs, hb⟩ := h
  let t (d : D) := a (s (e.symm d))
  let m := (FreeGroup.freeGroupCongr e.symm.toEquiv).trans b
  let f := a.comp (N.subtype.comp m.toMonoidHom)
  refine ⟨⟨t, fun d => ?_, f, ha.comp (N.subtype_injective.comp m.injective), ?_, fun d => ?_⟩⟩
  · have hh : e (QuotientGroup.mk' N (s (e.symm d))) = d := by
      rw [hs, e.apply_symm_apply]
    exact congrArg Subtype.val hh
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy : (m y).val ∈ (q.comp a).ker := by rw [hk]; exact (m y).2
      exact ⟨hy, show f y ∈ stabilizer P v by rw [← hr]; exact ⟨_, rfl⟩⟩
    intro hx
    have hm : x ∈ a.range := hr.symm ▸ (show x ∈ stabilizer P v from hx.2)
    obtain ⟨y, rfl⟩ := hm
    have hy : y ∈ N := by
      change y ∈ Subgroup.normalClosure {w}
      rw [← hk]
      exact hx.1
    obtain ⟨z, hz⟩ := m.surjective ⟨y, hy⟩
    exact ⟨z, congrArg a (congrArg Subtype.val hz)⟩
  change a (b (FreeGroup.map e.symm (FreeGroup.of d))).val = _
  rw [FreeGroup.map.of, hb, map_mul, map_mul, map_inv]

end B0192
