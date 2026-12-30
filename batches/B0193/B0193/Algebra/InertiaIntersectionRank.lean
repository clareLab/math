module

public import B0193.Algebra.CompactImageSpan
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID

public section

namespace B0193

open Module Submodule

theorem inertia_intersection_rank : Statements.InertiaIntersectionRank := by
  intro p d hp G D _ _ _ _ _ _ _ _ π cπ ℓ δ _ I J hI hJ hn
  let R := PadicInt p
  let V := Fin d → R
  let A := latticeImage π I
  let B := latticeImage π (I ⊓ J)
  let f := ℓ.comp A.subtype
  have hr : finrank R f.range = 1 := by
    obtain ⟨g, hg, h⟩ := hn
    let x : A := ⟨(π g).toAdd, subset_span ⟨g, hg, rfl⟩⟩
    have : Nontrivial f.range := ⟨⟨⟨f x, x, rfl⟩, 0, fun he => h (congrArg Subtype.val he)⟩⟩
    have hpos : 0 < finrank R f.range := (Module.finrank_pos_iff_of_free ..).mpr inferInstance
    have hle := f.range.subtype.finrank_le_finrank_of_injective f.range.subtype_injective
    rw [Module.finrank_self] at hle
    exact le_antisymm hle hpos
  have hB : B ≤ A := Submodule.span_mono (Set.image_mono fun _ hx => hx.1)
  have hk : B ≤ LinearMap.ker ℓ := by
    apply span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact ((hJ g).mp hg.2).1
  let u := (Submodule.inclusion hB).codRestrict (LinearMap.ker f) fun x => hk x.property
  have hu : Function.Injective u := fun _ _ h => Subtype.ext
    (congrArg (fun z : LinearMap.ker f => z.val.val) h)
  let n := Nat.card D
  have hn : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let a := (n : R) • (A.subtype.comp (LinearMap.ker f).subtype)
  have ha (x : LinearMap.ker f) : a x ∈ B := by
    have hx : x.val.val ∈ A := x.val.property
    change x.val.val ∈ (latticeImage π I : Set V) at hx
    rw [latticeImage, compact_image_span p G V π cπ I hI] at hx
    obtain ⟨g, hg, eg⟩ := hx
    have hz : ℓ x.val.val = 0 := x.property
    change (π g).toAdd = x.val.val at eg
    have hj : g ^ n ∈ J := by
      rw [hJ, map_pow, toAdd_pow, eg, map_nsmul, hz, smul_zero, map_pow]
      exact ⟨rfl, pow_card_eq_one'⟩
    apply subset_span
    refine ⟨g ^ n, ⟨I.pow_mem hg _, hj⟩, ?_⟩
    change (π (g ^ n)).toAdd = (n : R) • x.val.val
    rw [map_pow, toAdd_pow, eg, Nat.cast_smul_eq_nsmul]
  let v := a.codRestrict B ha
  have hv : Function.Injective v := by
    intro x y he
    have e : (n : R) • x.val.val = (n : R) • y.val.val := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext (smul_right_injective V hn e))
  have he := le_antisymm (u.finrank_le_finrank_of_injective hu)
    (v.finrank_le_finrank_of_injective hv)
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, hr, add_comm, ← he] at h
  exact h

end B0193
