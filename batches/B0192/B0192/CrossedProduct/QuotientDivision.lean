module

public import B0192.CrossedProduct.FiniteDivision
public import B0192.CrossedProduct.QuotientIndependence
public import B0192.Descent.Section

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
    {N : Subgroup G} [N.Normal] [N.FiniteIndex] {B : DivRep (X.sub N)}
    {s : G ⧸ N → G} {Y : CrossedProduct B.D (G ⧸ N)}
    (hb : X.IsHughesFree N B) (hs : ∀ a, (s a : G ⧸ N) = a)
    (q : X.R →+* Y.R) (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a)

include hb hs hq hu in
theorem hasUniqueLinnell_of_quotient_domain (hd : NoZeroDivisors Y.R) : X.HasUniqueLinnell := by
  classical
  let _ := Y.nontrivial
  let _ := Fintype.ofFinite (G ⧸ N)
  let _ : DivisionRing Y.R := DivisionRing.ofIsUnitOrEqZero Y.isUnit_or_eq_zero_of_finite
  let E : DivRep (Y.sub ⊤) := ⟨Y.R, (Y.sub ⊤).subtype⟩
  have he : E.IsEpic := by
    apply eq_top_iff.mpr
    intro x _
    exact Subfield.subset_closure ⟨⟨x, Y.mem_sub_top x⟩, rfl⟩
  let D := X.quotientRep q E
  have hi : Function.Injective D.map := (X.injective_quotient_representation hs hb.2.1 hq hu).comp
    (X.sub ⊤).subtype_injective
  let v (a : G ⧸ N) : (⊤ : Subgroup G) := ⟨s a, Subgroup.mem_top _⟩
  have ht (g : (⊤ : Subgroup G)) : ∃ a, (g : G) * (v a : G)⁻¹ ∈ N := by
    refine ⟨↑(g : G), ?_⟩
    change (g : G) * (s ↑(g : G))⁻¹ ∈ N
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs,
      mul_inv_cancel]
  let p : B.D →+* D.D := Y.coeff
  have hf : X.coefficientField D N ≤ p.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨_, (hq ⟨x.val, hx⟩).symm⟩
  refine X.hasUniqueLinnell_of_finiteIndex hb.1 (X.isLinnell_of_finiteIndex le_top hi
    (X.isEpic_quotientRep q hq hu E hb.2.2.1 he) (X.independentCosets_of_transversal ht ?_)
    (X.isLinnell_of_isHughesFree hb) p ?_)
  rotate_left
  · intro a b h
    change Y.coeff (B.map a) = q b.val
    rw [← hq, h]
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  choose d hd' using fun b => RingHom.mem_fieldRange.mp (hf (c b).2)
  have hz : ∑ b, Y.coeff (d b) * Y.unit b = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hc
    have heq : Y.coeff (d b) = (show Y.R from (c b).val) := hd' b
    change Y.coeff (d b) * (Y.unit b : Y.R) = (show Y.R from (c b).val) * q (X.unit (s b))
    rw [heq, hu]
  apply Subtype.ext
  rw [← hd', Y.eq_zero_of_sum_units d hz a, map_zero]
  rfl

end B0192.CrossedProduct
