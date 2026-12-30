module

public import B0192.Descent.Independence
public import B0192.Descent.Transversal

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {L M N : Subgroup G} {i : DivRep (X.sub L)} {j : DivRep (X.sub N)}

theorem independent_homogeneous_of_le (h : M ≤ N) (hn : N ≤ L) (hj : X.IsLinnell N j)
    (e : j.D →+* i.D)
    (he : ∀ s : X.sub N, ∀ t : X.sub L, (s : X.R) = t → e (j.map s) = i.map t)
    {ι : Type*} (s : Finset ι) (u : ι → X.homogeneousUnits L)
    (hu : ∀ a, (X.degree L (u a) : G) ∈ N)
    (hd : ∀ a ∈ s, ∀ b ∈ s,
      (X.degree L (u a) : G) * (X.degree L (u b) : G)⁻¹ ∈ M → a = b)
    (c : ι → i.D) (hc : ∀ a, c a ∈ X.coefficientField i M)
    (hz : ∑ a ∈ s, c a * (X.unitHom i (u a) : i.D) = 0) : ∀ a ∈ s, c a = 0 := by
  let g : ι → N := fun a => ⟨X.degree L (u a), hu a⟩
  let v := fun a => X.lift L (Subgroup.inclusion hn (g a))
  let d := fun a => (X.unitHom i (u a * (v a)⁻¹) : i.D)
  have hm : ∀ a, d a ∈ X.coefficientField i M := by
    intro a
    apply X.unitHom_mul_inv_mem
    rw [show X.degree L (v a) = X.degree L (u a) from X.degree_lift L _, mul_inv_cancel]
    exact M.one_mem
  have hh := X.sum_eq_zero_of_isLinnell h hn hj e he s g hd (fun a => c a * d a)
    (fun a => mul_mem (hc a) (hm a)) (by
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hz
      change c a * (X.unitHom i (u a * (v a)⁻¹) : i.D) * (X.unitHom i (v a) : i.D) = _
      rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_right])
  intro a ha
  exact (mul_eq_zero.mp (hh a ha)).resolve_right (Units.ne_zero _)

theorem independent_homogeneous_of_finiteIndex [N.FiniteIndex] (h : M ≤ N) (hn : N ≤ L)
    (hi : X.IndependentCosets i N) (hj : X.IsLinnell N j)
    (e : j.D →+* i.D)
    (he : ∀ s : X.sub N, ∀ t : X.sub L, (s : X.R) = t → e (j.map s) = i.map t)
    {ι : Type*} [Fintype ι] (u : ι → X.homogeneousUnits L)
    (hd : ∀ a b, (X.degree L (u a) : G) * (X.degree L (u b) : G)⁻¹ ∈ M → a = b)
    (c : ι → i.D) (hc : ∀ a, c a ∈ X.coefficientField i M)
    (hz : ∑ a, c a * (X.unitHom i (u a) : i.D) = 0) : ∀ a, c a = 0 := by
  classical
  let _ := Fintype.ofFinite (L ⧸ N.subgroupOf L)
  obtain ⟨r, hr, hr'⟩ := exists_right_transversal L N
  choose p hp using fun a => hr (X.degree L (u a))
  let v := fun a => u a * (X.lift L (r (p a)))⁻¹
  have hv : ∀ a, (X.degree L (v a) : G) ∈ N := fun a => by
    simpa only [v, map_mul, map_inv, X.degree_lift, Subgroup.coe_mul, Subgroup.coe_inv]
      using hp a
  let d := fun a => c a * (X.unitHom i (v a) : i.D)
  have hm : ∀ a, d a ∈ X.coefficientField i N := by
    intro a
    refine mul_mem (X.coefficientField_mono i h (hc a)) ?_
    apply X.unitClosure_le_coefficientField i N
    exact unit_mem_unitClosure _ _ (hv a)
  have hh := X.sum_eq_zero_of_cosets hi r hr' p d hm (by
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hz
    change c a * (X.unitHom i (v a) : i.D) * (X.unitHom i (X.lift L (r (p a))) : i.D) = _
    rw [mul_assoc, ← Units.val_mul, ← map_mul]
    simp only [v, inv_mul_cancel_right])
  intro k
  refine X.independent_homogeneous_of_le h hn hj e he _ v hv ?_ c hc (hh (p k)) k
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  intro a ha b hb hab
  have hab' : p a = p b := (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm
  apply hd
  rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← map_inv, ← map_mul] at hab ⊢
  simpa only [v, hab', mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using hab

end B0192.CrossedProduct
