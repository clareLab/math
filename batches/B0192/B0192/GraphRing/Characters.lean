module

public import B0192.GraphRing.SubgroupSeparability

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L : Subgroup G} {D : DivRep (X.sub L)}

theorem isLinnell_of_powerIndependentCharacters (he : D.IsEpic)
    (hi : HasPowerIndependentCharacters (X.degree L) (X.unitHom D)) :
    X.IsLinnell L D := by
  have hh (M : Subgroup G) (hm : M ≤ L) : X.IndependentCosets D M := by
    intro n g hg
    rw [← X.unitClosure_eq_coefficientField D hm, Fintype.linearIndependent_iff]
    intro c hc a
    apply Subtype.ext
    refine eq_zero_of_hasPowerIndependentCharacters (X.degree L) (X.unitHom D)
      (X.degree_negOne L) (X.unitHom_negOne D) (X.degree_surjective L) hi
      (M.subgroupOf L) n (fun j => X.lift L (g j)) ?_ (fun j => (c j).val)
      (fun j => (c j).2) hc a
    intro j k hjk
    rw [X.degree_lift, X.degree_lift] at hjk
    exact hg _ _ (Subgroup.mem_subgroupOf.1 hjk)
  exact ⟨X.injective_of_independentCosets_bot (hh ⊥ bot_le), he, hh⟩

theorem isPowerIndependentAlong_of_independentCosets {H : Subgroup L}
    {α : H →* Multiplicative ℤ} {M : Subgroup G} (hi : X.IndependentCosets D M)
    (hm : ∀ h : H, ((h : L) : G) ∈ M ↔ α h = 1) :
    IsPowerIndependentAlong (X.degree L) (X.unitHom D) α := by
  intro P hp β m hmpos heq t ht hβ S c hc hz j hj
  have he (x : L) (hx : x ∈ P) : (x : G) ∈ M ↔ x ∈ kernelSubgroup β := by
    have hh := hm ⟨x, hp hx⟩
    rw [mem_kernelSubgroup]
    have hα : α ⟨x, hp hx⟩ = 1 ↔ β ⟨x, hx⟩ = 1 := by
      have hzero (y : Multiplicative ℤ) : y = 1 ↔ Multiplicative.toAdd y = 0 := by
        rw [← ofAdd_eq_one, ofAdd_toAdd]
      rw [hzero, hzero, heq x hx]
      exact mul_eq_zero.trans (or_iff_right (by omega))
    exact hh.trans (hα.trans ⟨fun h => ⟨hx, h⟩, fun h => h.choose_spec⟩)
  have hk : kernelSubgroup β ≤ M.subgroupOf L := by
    intro x hx
    exact (he x (kernelSubgroup_le β hx)).2 hx
  let u := fun a : S => t ^ (a : ℤ)
  have hd : ∀ a b, (X.degree L (u a) : G) * (X.degree L (u b) : G)⁻¹ ∈ M → a = b := by
    intro a b hab
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← map_inv, ← map_mul] at hab
    unfold u at hab
    rw [← zpow_sub, map_zpow] at hab
    have h := (he _ (P.zpow_mem ht ((a : ℤ) - b))).1 hab
    exact Subtype.ext (sub_eq_zero.mp ((zpow_mem_kernelSubgroup_iff β ht hβ _).1 h))
  have hh := X.independent_homogeneous_of_independentCosets hi u hd (fun a => c a)
    (fun a => X.unitClosure_le_coefficientField D M (unitClosure_mono _ _ hk (hc a)))
    ((Finset.sum_coe_sort S (fun a => c a * (X.unitHom D (t ^ a) : D.D))).trans hz)
  exact hh ⟨j, hj⟩

end B0192.CrossedProduct
