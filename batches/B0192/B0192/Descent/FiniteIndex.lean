module

public import B0192.Descent.Criterion

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {L M N : Subgroup G} {i : DivRep (X.sub L)} {j : DivRep (X.sub N)}

theorem transversal_mul_injective {ι κ : Type*} {g : ι → L} {r : κ → M}
    (hg : ∀ a b, (g a : G) * (g b : G)⁻¹ ∈ M → a = b)
    (hr : ∀ a b, (r a : G) * (r b : G)⁻¹ ∈ N → a = b) (a b : ι × κ)
    (hab : (r a.2 : G) * (g a.1 : G) * ((r b.2 : G) * (g b.1 : G))⁻¹ ∈ M ⊓ N) :
    a = b := by
  obtain ⟨x, y⟩ := a
  obtain ⟨z, w⟩ := b
  change (r y : G) * (g x : G) * ((r w : G) * (g z : G))⁻¹ ∈ M ⊓ N at hab
  have he : x = z := by
    apply hg
    have hh := M.mul_mem (M.mul_mem (M.inv_mem (r y).2) hab.1) (r w).2
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh
  subst z
  have hy : y = w := by
    apply hr
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using! hab.2
  rw [hy]

theorem isLinnell_of_finiteIndex [N.FiniteIndex] (hn : N ≤ L)
    (hinj : Function.Injective i.map) (hepi : i.IsEpic) (hi : X.IndependentCosets i N)
    (hj : X.IsLinnell N j) (e : j.D →+* i.D)
    (he : ∀ s : X.sub N, ∀ t : X.sub L, (s : X.R) = t → e (j.map s) = i.map t) :
    X.IsLinnell L i := by
  classical
  refine ⟨hinj, hepi, fun M hM n g hg => ?_⟩
  let _ := Fintype.ofFinite (M ⧸ N.subgroupOf M)
  obtain ⟨r, hr, hr'⟩ := exists_right_transversal M N
  rw [Fintype.linearIndependent_iff]
  intro c hc
  choose d hd hsum using fun a => X.exists_sum_transversal i hM hr (c a)
  let u := fun a : Fin n × (M ⧸ N.subgroupOf M) =>
    X.lift L (Subgroup.inclusion hM (r a.2)) * X.lift L (g a.1)
  have hu : ∀ a b, (X.degree L (u a) : G) * (X.degree L (u b) : G)⁻¹ ∈ M ⊓ N → a = b := by
    intro a b hab
    simp only [u, map_mul, X.degree_lift, Subgroup.coe_mul] at hab
    exact transversal_mul_injective hg hr' a b hab
  have hz : ∑ a, d a.1 a.2 * (X.unitHom i (u a) : i.D) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hc
    change _ = (c a).val * i.map (X.subUnit L (g a))
    rw [← hsum a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [u, map_mul, Units.val_mul, X.coe_unitHom_lift, mul_assoc]
  have h0 := X.independent_homogeneous_of_finiteIndex (M := M ⊓ N) inf_le_right hn
    hi hj e he u hu (fun a => d a.1 a.2) (fun a => hd a.1 a.2) hz
  intro a
  apply Subtype.ext
  rw [← hsum a]
  exact Finset.sum_eq_zero fun b _ => by rw [show d a b = 0 from h0 (a, b), zero_mul]

theorem linnellFiniteIndexCriterion : LinnellFiniteIndexCriterion.{u} := by
  intro G K _ _ Y N _ i hinj hepi
  constructor
  · intro hi
    exact ⟨linnellRestriction G K Y ⊤ N i le_top hi, hi.2.2 N le_top⟩
  · rintro ⟨⟨j, hj, e, he⟩, hi⟩
    exact Y.isLinnell_of_finiteIndex le_top hinj hepi hi hj e he

end B0192.CrossedProduct
