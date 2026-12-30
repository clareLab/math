module

public import B0192.Topology.ChangeOfCoordinates
public import B0192.Topology.TwoComponents

@[expose] public noncomputable section

namespace B0192.FundamentalInclusion

open Set LoopCoordinates

universe u v

variable {X : Type u} [TopologicalSpace X] {o b : X} {U V : Set X}
  {r s : ∀ a : X, Path o a} {H : Type v} [Group H]

def componentValue (U V : Set X) (b : X) (z : H) (x : X) : H := by
  classical
  exact if JoinedIn (U ∩ V) b x then z else 1

theorem componentValue_eq (z : H) {x y : X} (h : JoinedIn (U ∩ V) x y) :
    componentValue U V b z x = componentValue U V b z y := by
  classical
  have he : JoinedIn (U ∩ V) b x ↔ JoinedIn (U ∩ V) b y :=
    ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩
  simp only [componentValue, he]

theorem overlap_representation (hu : o ∈ U) (hv : o ∈ V) (hr : StaysIn r U) (hs : StaysIn s V)
    (ha : (ambient hv).range ≤ (ambient hu).range)
    (ht : ∀ a, (JoinedIn (U ∩ V) b a → comparison r s a = comparison r s b) ∧
      (¬ JoinedIn (U ∩ V) b a → comparison r s a = 1))
    (f : (ambient hu).range →* H) (z : H)
    (hz : ∀ a c : (ambient hu).range, a.val * comparison r s b = comparison r s b * c.val ∧
      c.val ∈ (ambient hv).range →
      f a * z = z * f c) :
    ∃ w : PathWeight X H, Represents w hu hr (f.comp (ambient hu).rangeRestrict) ∧
      Represents (w.change (componentValue U V b z)) hv hs
        (f.comp ((Subgroup.inclusion ha).comp (ambient hv).rangeRestrict)) := by
  classical
  let d := componentValue U V b z
  let i := f.comp (ambient hu).rangeRestrict
  let j := f.comp ((Subgroup.inclusion ha).comp (ambient hv).rangeRestrict)
  let w : PathWeight X H := ⟨fun {x y} p =>
    if h : ∀ a, p a ∈ U then i (localCoord hu hr p h) else
      if k : ∀ a, p a ∈ V then d y * j (localCoord hv hs p k) * (d x)⁻¹ else 1⟩
  refine ⟨w, fun _ _ _ h => dite_eq_left h, ?_⟩
  intro x y p hp
  change (d y)⁻¹ * w.weight p * d x = j (localCoord hv hs p hp)
  by_cases h : ∀ a, p a ∈ U
  · have hxy : JoinedIn (U ∩ V) x y := ⟨p, fun a => ⟨h a, hp a⟩⟩
    have hd : d x = d y := componentValue_eq z hxy
    rw [← hd, mul_assoc, inv_mul_eq_iff_eq_mul]
    let a := (ambient hu).rangeRestrict (localCoord hu hr p h)
    let c := Subgroup.inclusion ha ((ambient hv).rangeRestrict (localCoord hv hs p hp))
    have he : a.val * comparison r s x = comparison r s y * c.val := by
      change ambient hu (localCoord hu hr p h) * _ = _ * ambient hv (localCoord hv hs p hp)
      rw [ambient_localCoord, ambient_localCoord]
      exact coord_comparison r s p
    have hw : w.weight p = f a := dite_eq_left h
    rw [hw]
    change f a * d x = d x * f c
    by_cases hx : JoinedIn (U ∩ V) b x
    · rw [(ht x).1 hx, (ht y).1 (hx.trans hxy)] at he
      rw [show d x = z from ite_eq_left hx]
      exact hz a c ⟨he, ⟨localCoord hv hs p hp, rfl⟩⟩
    rw [(ht x).2 hx, (ht y).2 (fun hy => hx (hy.trans hxy.symm)), mul_one, one_mul] at he
    rw [show d x = 1 from ite_eq_right hx, mul_one, one_mul, show a = c from Subtype.ext he]
  simp only [w, dite_eq_right h, dite_eq_left hp, mul_assoc, inv_mul_cancel_left,
    inv_mul_cancel, mul_one]

end B0192.FundamentalInclusion
