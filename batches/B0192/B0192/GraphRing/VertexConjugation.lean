module

public import B0192.Descent.ConjugateRepresentation
public import B0192.GraphRing.Uniqueness

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {x y : T.V} {g : G}

def stabilizerConjugation (T : TreeAction G) {x y : T.V} {g : G} (h : g • x = y) :
    X.sub (stabilizer G x) ≃+* X.sub (stabilizer G y) where
  toFun s := ⟨_, X.conjugate_mem_sub g (fun z hz => by
    rw [mem_stabilizer_iff] at hz ⊢
    rw [← h, mul_smul, inv_smul_smul, mul_smul, hz]) s.2⟩
  invFun s := ⟨((X.unit g)⁻¹ : X.Rˣ) * s.val * X.unit g, by
    obtain ⟨p, hp⟩ := X.sub_subset_termSet _ s.2
    dsimp only at hp
    rw [← hp, Finsupp.mul_sum, Finsupp.sum_mul]
    refine sum_mem fun a _ => ?_
    dsimp only
    obtain ⟨c, hc⟩ := X.exists_unit_inv g
    obtain ⟨d, hd⟩ := X.exists_term_mul_term c (p a) g⁻¹ a
    obtain ⟨e, he⟩ := X.mul (g⁻¹ * a) g
    rw [hc, hd, mul_assoc, he]
    refine mul_mem (X.coeff_mem_sub _ d) (mul_mem (X.coeff_mem_sub _ e)
      (X.unit_mem_sub ?_))
    rw [mem_stabilizer_iff, mul_smul, mul_smul, h, show (a : G) • y = y from a.2,
      ← h, inv_smul_smul]⟩
  left_inv s := Subtype.ext (by simp [mul_assoc])
  right_inv s := Subtype.ext (by simp [mul_assoc])
  map_add' s t := Subtype.ext (by simp [mul_add, add_mul])
  map_mul' s t := Subtype.ext (by simp [mul_assoc])

theorem stabilizerConjugation_unit (h : g • x = y) (a : stabilizer G x) :
    ∃ u : X.homogeneousUnits (stabilizer G y),
      (X.degree _ u : G) = MulAut.conj g a ∧
        u.val.val = X.stabilizerConjugation T h (X.subUnit _ a) := by
  obtain ⟨c, hc⟩ := X.mul g a
  obtain ⟨d, hd⟩ := X.exists_unit_inv g
  obtain ⟨b, hb⟩ := X.exists_term_mul_term c d (g * a) g⁻¹
  let v := Units.map (X.stabilizerConjugation T h).toRingHom.toMonoidHom (X.restrictUnit _ a)
  have he : (v.val : X.R) = X.coeff b * X.unit (MulAut.conj g a) := by
    change (X.unit g : X.R) * X.unit a * ((X.unit g)⁻¹ : X.Rˣ) = _
    rw [hc, hd, hb]
    rfl
  have ha : MulAut.conj g (a : G) ∈ stabilizer G y := by
    rw [mem_stabilizer_iff, MulAut.conj_apply, ← h, mul_smul, inv_smul_smul, mul_smul,
      show (a : G) • x = x from a.2]
  let u : X.homogeneousUnits (stabilizer G y) := ⟨v, b, _, ha, he⟩
  exact ⟨u, X.degreeFun_eq (u := u) he, rfl⟩

theorem isLinnell_stabilizerConjugation (h : g • x = y)
    {B : DivRep (X.sub (stabilizer G y))} (hB : X.IsLinnell _ B) :
    X.IsLinnell _ (B.comp (X.stabilizerConjugation T h).toRingHom) := by
  let e := X.stabilizerConjugation T h
  let C := B.comp e.toRingHom
  refine ⟨hB.1.comp e.injective, ?_, fun M hM n r hr => ?_⟩
  · change Subfield.closure (Set.range (B.map ∘ e)) = ⊤
    rw [e.surjective.range_comp]
    exact hB.2.1
  let P := M.map (MulAut.conj g).toMonoidHom
  have hp : P ≤ stabilizer G y := by
    rintro _ ⟨a, ha, rfl⟩
    change (g * a * g⁻¹) • y = y
    rw [← h, mul_smul, inv_smul_smul, mul_smul, show a • x = x from hM ha]
  have hc : X.coefficientField C M ≤ X.coefficientField B P := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Subfield.subset_closure ⟨e s, X.conjugate_mem_sub g
      (fun a ha => show g * a * g⁻¹ ∈ P from ⟨a, ha, rfl⟩) hs, rfl⟩
  choose v hv hv' using fun a => X.stabilizerConjugation_unit (T := T) h (r a)
  have hd (a b) (ha : (X.degree _ (v a) : G) * (X.degree _ (v b) : G)⁻¹ ∈ P) : a = b := by
    rw [hv, hv, ← map_inv, ← map_mul] at ha
    obtain ⟨z, hz, he⟩ := ha
    exact hr a b ((MulAut.conj g).injective he ▸ hz)
  rw [Fintype.linearIndependent_iff]
  intro c hz a
  let d : Fin n → B.D := fun k => (c k).val
  have hsum : ∑ k, d k * (X.unitHom B (v k) : B.D) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hz
    rw [X.coe_unitHom, hv']
    rfl
  have hh := X.independent_homogeneous_of_le (i := B) hp le_rfl hB (RingHom.id _)
    (fun s t h => congrArg B.map (Subtype.ext h)) Finset.univ v (fun k => (X.degree _ (v k)).2)
    (fun k _ l _ => hd k l) d (fun k => hc (c k).2) hsum a (Finset.mem_univ _)
  exact Subtype.ext hh

theorem exists_vertexConjugation {N : Subgroup G} [N.FiniteIndex]
    (hN : IsLocallyIndicable N) (h : g • x = y)
    {i : DivRep (X.sub (stabilizer G x))} {j : DivRep (X.sub (stabilizer G y))}
    (hi : X.IsLinnell _ i) (hj : X.IsLinnell _ j) :
    ∃! e : i.D ≃+* j.D, ∀ s, e (i.map s) = j.map (X.stabilizerConjugation T h s) :=
  X.existsUnique_ringEquiv_of_isLinnell hN hi (X.isLinnell_stabilizerConjugation (T := T) h hj)

end B0192.CrossedProduct
