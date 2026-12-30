module

public import B0192.Descent.FiniteIndex
public import B0192.Descent.Uniqueness
public import B0192.Fraction.Universal

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {L M N : Subgroup G} {i j : DivRep (X.sub L)}

theorem independentCosets_of_transversal {ι : Type*} {r : ι → L}
    (hr : ∀ g : L, ∃ a, (g : G) * (r a : G)⁻¹ ∈ M)
    (hi : LinearIndependent (X.coefficientField i M) (fun a => i.map (X.subUnit L (r a)))) :
    X.IndependentCosets i M := by
  intro n g hg
  choose p hp using fun a => hr (g a)
  have hinj : Function.Injective p := by
    intro a b hab
    apply hg
    have hh := M.mul_mem (hp a) (M.inv_mem (hp b))
    simpa only [hab, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using hh
  have hh := hi.comp p hinj
  rw [Fintype.linearIndependent_iff] at hh ⊢
  intro c hc a
  let d := fun k => X.unitHom i (X.lift L (g k) * (X.lift L (r (p k)))⁻¹)
  have hd : ∀ k, (d k : i.D) ∈ X.coefficientField i M := by
    intro k
    apply X.unitHom_mul_inv_mem
    rw [X.degree_lift, X.degree_lift]
    exact hp k
  have hz := hh (fun k => c k * ⟨_, hd k⟩) (by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hc
    change (c k).val * (d k : i.D) * (X.unitHom i (X.lift L (r (p k))) : i.D) = _
    unfold d
    rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
    rfl) a
  exact (mul_eq_zero.mp hz).resolve_right (fun he => (d a).ne_zero (congrArg Subtype.val he))

theorem isLinnell_of_ringEquiv (hi : X.IsLinnell L i) (e : i.D ≃+* j.D)
    (he : ∀ x, e (i.map x) = j.map x) : X.IsLinnell L j := by
  have hmap : j.map = e.toRingHom.comp i.map := RingHom.ext fun x => (he x).symm
  refine ⟨?_, DivRep.isEpic_of_ringEquiv hi.2.1 e he, fun M hM n g hg => ?_⟩
  · rw [hmap, RingHom.coe_comp]
    exact e.injective.comp hi.1
  have he' : ∀ x, e.symm (j.map x) = i.map x := fun x => by
    rw [← he, RingEquiv.symm_apply_apply]
  have hle : X.coefficientField j M ≤
      (X.coefficientField i M).comap e.symm.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    change e.symm (j.map s) ∈ X.coefficientField i M
    rw [he']
    exact Subfield.subset_closure ⟨s, hs, rfl⟩
  have hh := hi.2.2 _ hM n g hg
  rw [Fintype.linearIndependent_iff] at hh ⊢
  intro c hc a
  have hz := hh (fun k => ⟨e.symm (c k), hle (c k).2⟩) (by
    apply e.injective
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hc
    simp only [Subfield.smul_def, smul_eq_mul, map_mul, he, RingEquiv.apply_symm_apply]) a
  have h0 : e.symm (c a) = 0 := congrArg Subtype.val hz
  exact Subtype.ext (by simpa using h0)

theorem hasUniqueLinnell_of_finiteIndex [N.FiniteIndex] (hN : IsLocallyIndicable N)
    {i : DivRep (X.sub ⊤)} (hi : X.IsLinnell ⊤ i) : X.HasUniqueLinnell :=
  ⟨i, hi, fun j hj => virtuallyLocallyIndicableUniqueness G K X ⊤ N i j le_top hN hi hj⟩

theorem section_basis [N.Normal] [N.FiniteIndex] {i : DivRep (X.sub ⊤)} (hi : X.IsLinnell ⊤ i)
    (s : G ⧸ N → G) (hs : ∀ f, (s f : G ⧸ N) = f) :
    LinearIndependent (X.coefficientField i N)
      (fun f => i.map (X.subUnit ⊤ ⟨s f, Subgroup.mem_top _⟩)) ∧
    Submodule.span (X.coefficientField i N)
      (Set.range fun f => i.map (X.subUnit ⊤ ⟨s f, Subgroup.mem_top _⟩)) = ⊤ := by
  apply linnellTransversalBasis G K X ⊤ N i le_top hi (G ⧸ N) _
  · intro g
    refine ⟨↑(g : G), ?_⟩
    have hh := QuotientGroup.eq_iff_div_mem.1 (hs ↑(g : G)).symm
    rw [div_eq_mul_inv] at hh
    exact hh
  · intro a b hab
    have he : (s a : G ⧸ N) = s b := QuotientGroup.eq_iff_div_mem.2 (by
      rw [div_eq_mul_inv]; exact hab)
    exact (hs a).symm.trans (he.trans (hs b))

end B0192.CrossedProduct
