module

public import B0192.Topology.ProductNeighborhood

public section

namespace B0192.FundamentalInclusion

open Set unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {U V : Set X} (e : V ≃ₜ Y × ℝ)
    (h : ∀ a : V, a.val ∈ U ↔ (e a).2 ≠ 0)

include h

theorem punctured_inclusion {x : X} (hx : x ∈ U ∩ V) :
    Function.Bijective (inclusion hx inter_subset_right) := by
  let i : U ∩ V ⊆ V := inter_subset_right
  let a : ↥(U ∩ V) := ⟨x, hx⟩
  let j := inclusion hx i
  let f := FundamentalGroup.map (firstCoordinate e i) a
  let g := FundamentalGroup.map (firstCoordinate e (Subset.refl V)) (Set.inclusion i a)
  have he (z) : g (j z) = f z := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective z.asHom
    change g (j (FundamentalGroup.fromPath z.asHom)) = f (FundamentalGroup.fromPath z.asHom)
    rw [← hp]
    rfl
  have hf : Function.Bijective f := firstCoordinate_bijective e i a (by
    intro w b hb
    refine ⟨(h b).mpr ?_, b.2⟩
    rw [hb]
    exact (h (Set.inclusion i w)).mp w.2.1)
  have hg : Function.Bijective g := firstCoordinate_bijective e (Subset.refl V) _
    (fun _ z _ => z.2)
  change Function.Bijective j
  refine ⟨fun z w hz => hf.1 (by rw [← he, ← he, hz]), fun y => ?_⟩
  obtain ⟨z, hz⟩ := hf.2 (g y)
  exact ⟨z, hg.1 ((he z).trans hz)⟩

theorem joined_of_same_sign [PathConnectedSpace Y] (a b : V)
    (hs : (e a).2 < 0 ∧ (e b).2 < 0 ∨ 0 < (e a).2 ∧ 0 < (e b).2) :
    JoinedIn (U ∩ V) a.val b.val := by
  let p := PathConnectedSpace.somePath (e a).1 (e b).1
  let f (t : I) := (1 - (t : ℝ)) * (e a).2 + t * (e b).2
  have hf : Continuous f := by unfold f; fun_prop
  have hn (t : I) : f t ≠ 0 := by
    unfold f
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases t.2.1.eq_or_lt with ht | ht
      · simpa only [← ht, sub_zero, one_mul, zero_mul, add_zero] using ha.ne
      exact ne_of_lt (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) ha.le)
        (mul_neg_of_pos_of_neg ht hb))
    rcases t.2.1.eq_or_lt with ht | ht
    · simpa only [← ht, sub_zero, one_mul, zero_mul, add_zero] using ha.ne'
    exact ne_of_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.2.2) ha.le) (mul_pos ht hb))
  let q (t : I) := e.symm (p t, f t)
  have hq : Continuous q := e.symm.continuous.comp (p.continuous.prodMk hf)
  have ha : q 0 = a := by simp [q, f]
  have hb : q 1 = b := by simp [q, f]
  refine ⟨⟨⟨fun t => (q t).val, continuous_subtype_val.comp hq⟩, congrArg Subtype.val ha,
    congrArg Subtype.val hb⟩, fun t => ⟨(h (q t)).mpr ?_, (q t).2⟩⟩
  simpa only [q, e.apply_symm_apply] using hn t

theorem not_joined_of_opposite_sign (a b : V) (ha : (e a).2 < 0) (hb : 0 < (e b).2) :
    ¬ JoinedIn (U ∩ V) a.val b.val := by
  rintro ⟨p, hp⟩
  let q (t : I) : V := ⟨p t, (hp t).2⟩
  have hq : Continuous q := p.continuous.subtype_mk _
  have hx : q 0 = a := Subtype.ext p.source
  have hy : q 1 = b := Subtype.ext p.target
  have hs : (0 : ℝ) ∈ Icc (e (q 0)).2 (e (q 1)).2 := by
    rw [hx, hy]
    exact ⟨ha.le, hb.le⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (e.continuous.comp hq).snd hs
  exact (h (q t)).mp (hp t).1 ht

theorem two_sides [PathConnectedSpace Y] :
    ∃ (o b : X) (_ : o ∈ U ∩ V) (_ : b ∈ U ∩ V), ¬ JoinedIn (U ∩ V) b o ∧
      ∀ a ∈ U ∩ V, JoinedIn (U ∩ V) o a ∨ JoinedIn (U ∩ V) b a := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let a := e.symm (y, 1)
  let b := e.symm (y, -1)
  have ha : 0 < (e a).2 := by simp [a]
  have hb : (e b).2 < 0 := by simp [b]
  refine ⟨a.val, b.val, ⟨(h a).mpr ha.ne', a.2⟩, ⟨(h b).mpr hb.ne, b.2⟩,
    not_joined_of_opposite_sign e h b a hb ha, fun x hx => ?_⟩
  let z : V := ⟨x, hx.2⟩
  rcases lt_or_gt_of_ne ((h z).mp hx.1) with hz | hz
  · exact Or.inr (joined_of_same_sign e h b z (Or.inl ⟨hb, hz⟩))
  exact Or.inl (joined_of_same_sign e h a z (Or.inr ⟨ha, hz⟩))

end B0192.FundamentalInclusion
