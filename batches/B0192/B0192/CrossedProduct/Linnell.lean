module

public import B0192.CrossedProduct.HomogeneousUnits
public import B0192.Hughes.CosetIndependence

@[expose] public section

namespace B0192

universe u

section Powers

variable {U G : Type*} [Group U] [Group G] (deg : U →* G) {D : Type*} [DivisionRing D]
  (φ : U →* Dˣ)

theorem powers_independent_of_degree_eq {N : Subgroup G} {t t₀ : U} (h : deg t = deg t₀)
    (hind : ∀ (S : Finset ℤ) (c : ℤ → D), (∀ j, c j ∈ unitClosure deg φ N) →
      ∑ j ∈ S, c j * (φ t₀ : D) ^ j = 0 → ∀ j ∈ S, c j = 0)
    (S : Finset ℤ) (c : ℤ → D) (hc : ∀ j, c j ∈ unitClosure deg φ N)
    (hsum : ∑ j ∈ S, c j * (φ (t ^ j) : D) = 0) : ∀ j ∈ S, c j = 0 := by
  have hκ : ∀ j : ℤ, deg (t ^ j * t₀ ^ (-j)) ∈ N := fun j => by
    rw [map_mul, map_zpow, map_zpow, h, ← zpow_add, add_neg_cancel, zpow_zero]
    exact N.one_mem
  have h0 := hind S (fun j => c j * (φ (t ^ j * t₀ ^ (-j)) : D))
    (fun j => Subfield.mul_mem _ (hc j) (unit_mem_unitClosure deg φ (hκ j))) (by
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← Units.val_zpow_eq_zpow_val, ← map_zpow, ← Units.val_mul, ← map_mul,
        mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one])
  intro j hj
  exact (mul_eq_zero.1 (h0 j hj)).resolve_right (Units.ne_zero _)

theorem sum_eq_zero_of_linearIndependent {F : Subfield D} {v : ℤ → D}
    (h : LinearIndependent F v) (S : Finset ℤ) (c : ℤ → D) (hc : ∀ j, c j ∈ F)
    (hsum : ∑ j ∈ S, c j * v j = 0) : ∀ j ∈ S, c j = 0 := by
  intro j hj
  exact congrArg Subtype.val (linearIndependent_iff'.1 h S (fun j => ⟨c j, hc j⟩) hsum j hj)

end Powers

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)

theorem map_kernelSubgroup {L : Subgroup G} {H : Subgroup L} (χ : H →* Multiplicative ℤ)
    (e : H ≃* H.map L.subtype) (he : ∀ w, ((e w : H.map L.subtype) : G) = ((w : L) : G)) :
    (χ.comp e.symm.toMonoidHom).ker.map (H.map L.subtype).subtype =
      (kernelSubgroup χ).map L.subtype := by
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, kernelSubgroup]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(e.symm y : L), ⟨e.symm y, hy, rfl⟩, ?_⟩
    show ((e.symm y : L) : G) = (y : G)
    rw [← he, e.apply_symm_apply]
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨e w, ?_, he w⟩
    show χ (e.symm (e w)) = 1
    rw [e.symm_apply_apply]
    exact hw

theorem isFinitelyPowerIndependent_of_isHughesFree {L : Subgroup G} {i : DivRep (X.sub L)}
    (hi : X.IsHughesFree L i) : IsFinitelyPowerIndependent (X.degree L) (X.unitHom i) := by
  intro H hH hfg χ hχ t ht hχt S c hc hsum
  obtain ⟨e, he⟩ : ∃ e : H ≃* H.map L.subtype,
      ∀ w, ((e w : H.map L.subtype) : G) = ((w : L) : G) :=
    ⟨H.equivMapOfInjective L.subtype L.subtype_injective, fun _ => rfl⟩
  have hH'L : H.map L.subtype ≤ L := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hne : H.map L.subtype ≠ ⊥ := fun h =>
    hH ((Subgroup.map_eq_bot_iff_of_injective H L.subtype_injective).1 h)
  have hfg' : (H.map L.subtype).FG := by
    have := hfg
    exact IsMulFG.of_surjective (L.subtype.subgroupMap H) (L.subtype.subgroupMap_surjective H)
  have hχ' : Function.Surjective (χ.comp e.symm.toMonoidHom) := hχ.comp e.symm.surjective
  have hχs : (χ.comp e.symm.toMonoidHom) (e ⟨X.degree L t, ht⟩) = Multiplicative.ofAdd 1 := by
    show χ (e.symm (e ⟨X.degree L t, ht⟩)) = _
    rw [e.symm_apply_apply]
    exact hχt
  have hli := hi.2.2.2 (H.map L.subtype) hH'L hne hfg' _ hχ' _ hχs
  rw [map_kernelSubgroup χ e he,
    ← X.unitClosure_eq_coefficientField i (Subgroup.map_subtype_le (kernelSubgroup χ)),
    show ((kernelSubgroup χ).map L.subtype).subgroupOf L = kernelSubgroup χ from
      Subgroup.comap_map_eq_self_of_injective L.subtype_injective _] at hli
  refine powers_independent_of_degree_eq (X.degree L) (X.unitHom i)
    (t₀ := X.lift L ⟨((e ⟨X.degree L t, ht⟩ : H.map L.subtype) : G), hH'L (e _).2⟩) ?_ ?_
    S c hc hsum
  · rw [X.degree_lift]
    exact Subtype.ext (he ⟨X.degree L t, ht⟩).symm
  · intro S' c' hc' hsum'
    exact sum_eq_zero_of_linearIndependent hli S' c' hc' hsum'

theorem isLinnell_of_isHughesFree {L : Subgroup G} {i : DivRep (X.sub L)}
    (hi : X.IsHughesFree L i) : X.IsLinnell L i := by
  refine ⟨hi.2.1, hi.2.2.1, fun M hM n g hg => ?_⟩
  have h := linearIndependent_of_isFinitelyPowerIndependent (X.degree L) (X.unitHom i)
    (X.degree_negOne L) (X.unitHom_negOne i) (X.degree_surjective L) hi.1
    (X.isFinitelyPowerIndependent_of_isHughesFree hi) (M.subgroupOf L) n
    (fun j => X.lift L (g j)) (fun a b hab => hg a b (by
      rw [X.degree_lift, X.degree_lift] at hab
      simpa using Subgroup.mem_subgroupOf.1 hab))
  rw [X.unitClosure_eq_coefficientField i hM] at h
  exact h

end CrossedProduct

end B0192
