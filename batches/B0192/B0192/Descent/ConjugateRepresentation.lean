module

public import B0192.Descent.Conjugation

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} [hN : N.Normal] {B : DivRep (X.sub N)}

theorem isLinnell_conjugation (hB : X.IsLinnell N B) (g : G) :
    X.IsLinnell N (B.comp (X.conjugation N g).toRingHom) := by
  let e := X.conjugation N g
  let C := B.comp e.toRingHom
  refine ⟨hB.1.comp e.injective, ?_, fun M hM n r hr => ?_⟩
  · have hh : Set.range C.map = Set.range B.map := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨e a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨e.symm a, congrArg B.map (e.apply_symm_apply a)⟩
    change Subfield.closure (Set.range C.map) = ⊤
    rw [hh]
    exact hB.2.1
  let P := M.map (MulAut.conj g).toMonoidHom
  have hp : P ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact hN.conj_mem x (hM hx) g
  have hc : X.coefficientField C M ≤ X.coefficientField B P := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Subfield.subset_closure ⟨e x, X.conjugate_mem_sub g
      (fun a ha => show g * a * g⁻¹ ∈ P from ⟨a, ha, rfl⟩) hx, rfl⟩
  choose v hv hv' using fun a => X.conjugation_unit g (r a)
  have hd (a b) (h : (X.degree N (v a) : G) * (X.degree N (v b) : G)⁻¹ ∈ P) : a = b := by
    rw [hv, hv, ← map_inv, ← map_mul] at h
    obtain ⟨x, hx, he⟩ := h
    exact hr a b ((MulAut.conj g).injective he ▸ hx)
  rw [Fintype.linearIndependent_iff]
  intro c hz a
  let d : Fin n → B.D := fun k => (c k).val
  have hsum : ∑ k, d k * (X.unitHom B (v k) : B.D) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hz
    rw [X.coe_unitHom, hv']
    rfl
  have hh := X.independent_homogeneous_of_le (i := B) hp le_rfl hB (RingHom.id _)
    (fun s t h => congrArg B.map (Subtype.ext h)) Finset.univ v (fun k => (X.degree N (v k)).2)
    (fun k _ l _ => hd k l) d (fun k => hc (c k).2) hsum a
    (Finset.mem_univ _)
  exact Subtype.ext hh

theorem exists_conjugation (hB : X.IsHughesFree N B) (g : G) :
    ∃ θ : B.D →+* B.D, ∀ x, θ (B.map x) = B.map (X.conjugation N g x) :=
  X.exists_ringHom_of_isHughesFree hB (X.isHughesFree_of_isLinnell hB.1
    (X.isLinnell_conjugation (X.isLinnell_of_isHughesFree hB) g))

end B0192.CrossedProduct
