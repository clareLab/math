module

public import B0192.Topology.LoopGenerators
public import B0192.Topology.OverlapRepresentation
public import B0192.Tree.HNNCharacter
public import B0192.Tree.HNNStabilizer

public section

namespace B0192.FundamentalInclusion

open Set LoopCoordinates

universe u

variable {X : Type u} [TopologicalSpace X] {o b : X} {U V : Set X}

theorem hnn_of_open_cover (hm : IsThreeManifold X) (ho : o ∈ U ∩ V) (hb : b ∈ U ∩ V)
    (hn : ¬ JoinedIn (U ∩ V) b o)
    (hc : ∀ a ∈ U ∩ V, JoinedIn (U ∩ V) o a ∨ JoinedIn (U ∩ V) b a)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (pu : IsPathConnected U) (pv : IsPathConnected V)
    (ha : (ambient ho.2).range ≤ (ambient ho.1).range) :
    ∃ t : FundamentalGroup X o, IsHNN (ambient ho.1).range.subtype t
      (fun a c => a.val * t = t * c.val ∧ c.val ∈ (ambient ho.2).range) := by
  classical
  obtain ⟨r, s, hr, hs, he, he', ht⟩ := two_component_paths ho hb hn hc huv pu pv
  let t := comparison r s b
  let L := (ambient ho.1).range
  have ht' (a) : comparison r s a = comparison r s b ∨ comparison r s a = 1 :=
    (Classical.em (JoinedIn (U ∩ V) b a)).imp (ht a).1 (ht a).2
  have hi := two_component_induction ho.1 ho.2 hu hv huv hr hs he ha ht'
  refine ⟨t, fun _ _ h => h.1, hi, ?_⟩
  intro H _ f z hz
  obtain ⟨w, hw, hw'⟩ := overlap_representation ho.1 ho.2 hr hs ha ht f z hz
  have hp := hw.covering hw' hm hu hv huv
  let _ := hp.fundamentalGroupMulAction o
  have hl (a : L) (y : H) : a.val • w.point o y = w.point o (f a * y) := by
    obtain ⟨x, hx⟩ := a.2
    have hh : (ambient ho.1).rangeRestrict x = a := Subtype.ext hx
    have hm' := hw.monodromy he hp x y
    rw [MonoidHom.comp_apply, hh, hx] at hm'
    exact hm'
  have hu' (y : H) : t • w.point o y = w.point o (z * y) := by
    have hh := hw.transition_monodromy hw' hp he he'
      (show componentValue U V b z o = 1 from ite_eq_right hn) hb y
    rw [show componentValue U V b z b = z from ite_eq_left (JoinedIn.refl hb)] at hh
    exact hh
  have htrans (g : FundamentalGroup X o) : ∃ a : H, ∀ y, g • w.point o y = w.point o (a * y) := by
    refine hi (fun g => ∃ a : H, ∀ y, g • w.point o y = w.point o (a * y))
      ⟨1, fun _ => by rw [one_smul, one_mul]⟩ ?_ ?_ ?_ g
    · rintro g a ⟨c, hc'⟩
      exact ⟨c * f a, fun y => by rw [mul_smul, hl, hc', mul_assoc]⟩
    · rintro g ⟨c, hc'⟩
      exact ⟨c * z, fun y => by rw [mul_smul, hu', hc', mul_assoc]⟩
    rintro g ⟨c, hc'⟩
    refine ⟨c * z⁻¹, fun y => ?_⟩
    have hh := hu' (z⁻¹ * y)
    rw [mul_inv_cancel_left] at hh
    change (g * t⁻¹) • _ = _
    rw [mul_smul, ← hh, inv_smul_smul, hc', mul_assoc]
  choose k hk using htrans
  have hinj : Function.Injective (w.point o) := fun _ _ e =>
    congrArg PathWeight.Bundle.value (congrArg Subtype.val e)
  have hmul (x y) : k (x * y) = k x * k y := by
    apply hinj
    have hh := hk (x * y) 1
    rw [mul_smul, hk y, hk x, mul_one, mul_one] at hh
    exact hh.symm
  refine ⟨MonoidHom.mk' k hmul, fun a => hinj ?_, hinj ?_⟩
  · exact (show w.point o (k a.val) = w.point o (f a) by
      simpa only [mul_one] using ((hk a.val 1).symm.trans (hl a 1)))
  exact (show w.point o (k t) = w.point o z by
    simpa only [mul_one] using ((hk t 1).symm.trans (hu' 1)))


end B0192.FundamentalInclusion
