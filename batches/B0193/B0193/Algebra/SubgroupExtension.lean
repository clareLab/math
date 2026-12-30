module

public import B0193.Statements.Main

public section

namespace B0193

theorem subgroup_extension {G A : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group A] [TopologicalSpace A]
    (H I : Subgroup G) [H.Normal] [CompactSpace H] [CompactSpace I]
    (ht : ∀ g : G, ∃ h : H, ∃ i : I, h.val * i.val = g)
    (f : H →* A) (hf : Continuous f)
    (hi : ∀ h : H, h.val ∈ I → f h = 1)
    (hc : ∀ (i : I) (h : H), f (MulAut.conjNormal i.val h) = f h) :
    ∃ F : G →* A, Continuous F ∧ ∀ (h : H) (i : I), F (h.val * i.val) = f h := by
  have ht' := ht
  choose a b hab using ht'
  have he (h : H) (i : I) : f (a (h.val * i.val)) = f h := by
    let x := h.val * i.val
    have hu : (h⁻¹ * a x : H).val ∈ I := by
      change h.val⁻¹ * (a x).val ∈ I
      have hh : (a x).val = (h.val * i.val) * (b x).val⁻¹ :=
        eq_mul_inv_iff_mul_eq.mpr (hab x)
      rw [hh, ← mul_assoc, inv_mul_cancel_left]
      exact I.mul_mem i.property (I.inv_mem (b x).property)
    have h1 := hi _ hu
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  let F : G →* A :=
    { toFun := fun g => f (a g)
      map_one' := by simpa using he 1 1
      map_mul' := by
        intro x y
        obtain ⟨h, i, rfl⟩ := ht x
        obtain ⟨k, j, rfl⟩ := ht y
        have hmul : h.val * i.val * (k.val * j.val) =
            (h * MulAut.conjNormal i.val k).val * (i * j).val := by
          change _ = h.val * (i.val * k.val * i.val⁻¹) * (i.val * j.val)
          simp only [mul_assoc, inv_mul_cancel_left]
        rw [hmul, he, he, he, map_mul, hc] }
  refine ⟨F, ?_, he⟩
  let u := fun z : H × I => z.1.val * z.2.val
  have cu : Continuous u := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have su : Function.Surjective u := fun g => ⟨(a g, b g), hab g⟩
  apply (cu.isClosedMap.isQuotientMap cu su).continuous_iff.mpr
  exact (hf.comp continuous_fst).congr fun z => (he z.1 z.2).symm

end B0193
