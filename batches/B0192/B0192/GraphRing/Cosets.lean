module

public import B0192.GraphRing.FiniteQuotient

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L M N : Subgroup G} {D : DivRep (X.sub L)}

theorem independent_homogeneous_of_independentCosets
    (hi : X.IndependentCosets D N) {ι : Type*} [Fintype ι] (u : ι → X.homogeneousUnits L)
    (hd : ∀ a b, (X.degree L (u a) : G) * (X.degree L (u b) : G)⁻¹ ∈ N → a = b)
    (c : ι → D.D) (hc : ∀ a, c a ∈ X.coefficientField D N)
    (hz : ∑ a, c a * (X.unitHom D (u a) : D.D) = 0) : ∀ a, c a = 0 := by
  let r := fun a => X.degree L (u a)
  let v := fun a => X.lift L (r a)
  let d := fun a => (X.unitHom D (u a * (v a)⁻¹) : D.D)
  have hm (a) : d a ∈ X.coefficientField D N := by
    apply X.unitHom_mul_inv_mem
    rw [show X.degree L (v a) = X.degree L (u a) from X.degree_lift L _, mul_inv_cancel]
    exact N.one_mem
  have hh := X.sum_eq_zero_of_independentCosets hi Finset.univ r (fun a _ b _ => hd a b)
    (fun a => c a * d a) (fun a _ => mul_mem (hc a) (hm a)) (by
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hz
      change c a * (X.unitHom D (u a * (v a)⁻¹) : D.D) * (X.unitHom D (v a) : D.D) = _
      rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_right])
  exact fun a => (mul_eq_zero.mp (hh a (Finset.mem_univ _))).resolve_right (Units.ne_zero _)

theorem linearIndependent_of_finiteQuotient [N.FiniteIndex] (hM : M ≤ L)
    (hi : X.IndependentCosets D N) {n : ℕ} (g : Fin n → L)
    (hg : ∀ a b, (g a : G) * (g b : G)⁻¹ ∈ M ⊔ N → a = b) :
    LinearIndependent (X.coefficientField D M) fun a => D.map (X.subUnit L (g a)) := by
  classical
  let _ := Fintype.ofFinite (M ⧸ N.subgroupOf M)
  obtain ⟨r, hr, hr'⟩ := exists_right_transversal M N
  rw [Fintype.linearIndependent_iff]
  intro c hc
  choose d hd hsum using fun a => X.exists_sum_transversal D hM hr (c a)
  let u := fun a : Fin n × (M ⧸ N.subgroupOf M) =>
    X.lift L (Subgroup.inclusion hM (r a.2)) * X.lift L (g a.1)
  have hu : ∀ a b, (X.degree L (u a) : G) * (X.degree L (u b) : G)⁻¹ ∈ N → a = b := by
    rintro ⟨a, y⟩ ⟨b, z⟩ hab
    simp only [u, map_mul, X.degree_lift, Subgroup.coe_mul] at hab
    change (r y : G) * (g a : G) * ((r z : G) * (g b : G))⁻¹ ∈ N at hab
    have hl : M ≤ M ⊔ N := le_sup_left
    have hn : N ≤ M ⊔ N := le_sup_right
    have he : a = b := hg _ _ (by
      have hh := mul_mem (mul_mem (inv_mem (hl (r y).2)) (hn hab)) (hl (r z).2)
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh)
    subst b
    have hy : y = z := hr' _ _ (by simpa only [mul_inv_rev, mul_assoc,
      mul_inv_cancel_left] using hab)
    rw [hy]
  have hz : ∑ a, d a.1 a.2 * (X.unitHom D (u a) : D.D) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hc
    change _ = (c a).val * D.map (X.subUnit L (g a))
    rw [← hsum a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [u, map_mul, Units.val_mul, X.coe_unitHom_lift, mul_assoc]
  have h0 := X.independent_homogeneous_of_independentCosets hi u hu (fun a => d a.1 a.2)
    (fun a => X.coefficientField_mono D inf_le_right (hd a.1 a.2)) hz
  intro a
  apply Subtype.ext
  rw [← hsum a]
  exact Finset.sum_eq_zero fun b _ => by rw [show d a b = 0 from h0 (a, b), zero_mul]

end B0192.CrossedProduct
