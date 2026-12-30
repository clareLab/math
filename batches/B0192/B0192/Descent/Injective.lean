module

public import B0192.GraphRing.Restriction

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} {ι : Type*} [Fintype ι] {r : ι → G}

theorem exists_sum_sub_mul_unit (hr : ∀ g, ∃ a, g * (r a)⁻¹ ∈ N) (x : X.R) :
    ∃ c : ι → X.sub N, ∑ a, (c a : X.R) * (X.unit (r a) : X.R) = x := by
  classical
  choose p hp using hr
  obtain ⟨f, hf⟩ := X.bijective.2 x
  let y := fun g => X.coeff (f g) * (X.unit g : X.R)
  let z := fun a => ∑ g ∈ f.support.filter (fun g => p g = a), y g
  have hz : ∀ a, z a * ((X.unit (r a))⁻¹ : X.Rˣ) ∈ X.sub N := by
    intro a
    unfold z
    rw [Finset.sum_mul]
    refine sum_mem fun g hg => ?_
    have hga := (Finset.mem_filter.1 hg).2
    obtain ⟨c, hc⟩ := X.exists_unit_inv (r a)
    obtain ⟨d, hd⟩ := X.exists_term_mul_term (f g) c g (r a)⁻¹
    unfold y
    rw [hc, hd]
    exact mul_mem (X.coeff_mem_sub N d) (X.unit_mem_sub (hga ▸ hp g))
  refine ⟨fun a => ⟨_, hz a⟩, ?_⟩
  simp only [Units.inv_mul_cancel_right]
  change ∑ a, z a = x
  simp only [z, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) hf
  simp [y]

theorem injective_of_transversal {D : Type*} [DivisionRing D] (f : X.R →+* D)
    (F : Subfield D) (hf : ∀ x : X.sub N, f x ∈ F)
    (hinj : ∀ x : X.sub N, f x = 0 → x = 0) (hr : ∀ g, ∃ a, g * (r a)⁻¹ ∈ N)
    (hli : LinearIndependent F (fun a => f (X.unit (r a)))) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  obtain ⟨c, rfl⟩ := X.exists_sum_sub_mul_unit hr x
  rw [map_sum] at hx
  simp only [map_mul] at hx
  rw [Fintype.linearIndependent_iff] at hli
  have hc := hli (fun a => ⟨_, hf (c a)⟩) hx
  refine Finset.sum_eq_zero fun a _ => ?_
  have h0 := hinj (c a) (congrArg Subtype.val (hc a))
  rw [h0, ZeroMemClass.coe_zero, zero_mul]

end B0192.CrossedProduct
