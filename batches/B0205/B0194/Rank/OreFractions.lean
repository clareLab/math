module

public import B0194.Rank.OreCondition

@[expose] public noncomputable section

namespace B0194

open OreLocalization
open scoped nonZeroDivisors

variable {R D D' : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
  [DivisionRing D] [DivisionRing D'] {φ : R →+* D} {ψ : R →+* D'}

section Fractions

variable [OreSet R⁰]

omit [Nontrivial R] [NoZeroDivisors R] in
theorem numerator_injective : Function.Injective (numeratorRingHom : R →+* R[R⁰⁻¹]) :=
  numeratorHom_inj fun _ h => h.1

theorem exists_left_denominator (x : R[R⁰⁻¹]) :
    ∃ a b : R, a ≠ 0 ∧ numeratorRingHom a * x = numeratorRingHom b := by
  induction x using OreLocalization.ind with
  | _ b s =>
    exact ⟨s, b, mem_nonZeroDivisors_iff_ne_zero.mp s.property, OreLocalization.mul_cancel⟩

theorem closure_numerator :
    Subfield.closure (Set.range (numeratorRingHom : R →+* R[R⁰⁻¹])) = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨a, b, ha, he⟩ := exists_left_denominator x
  have hn : (numeratorRingHom a : R[R⁰⁻¹]) ≠ 0 :=
    fun h => ha (numerator_injective (h.trans (map_zero _).symm))
  rw [← inv_mul_cancel_left₀ hn x, he]
  exact Subfield.mul_mem _ (Subfield.inv_mem _ (Subfield.subset_closure ⟨a, rfl⟩))
    (Subfield.subset_closure ⟨b, rfl⟩)

theorem exists_ore_lift (hi : Function.Injective φ) :
    ∃ f : R[R⁰⁻¹] →+* D, ∀ a : R, f (numeratorRingHom a) = φ a := by
  let u : R⁰ →* Dˣ :=
    { toFun := fun s => Units.mk0 (φ s.val) fun h =>
        mem_nonZeroDivisors_iff_ne_zero.mp s.property (hi (h.trans (map_zero φ).symm))
      map_one' := Units.ext (map_one φ)
      map_mul' := fun x y => Units.ext (map_mul φ x.val y.val) }
  exact ⟨universalHom φ u (fun _ => rfl), fun _ => universalHom_commutes _ _ _⟩

theorem exists_ore_equiv (hi : Function.Injective φ) (hc : Subfield.closure (Set.range φ) = ⊤) :
    ∃ f : R[R⁰⁻¹] ≃+* D, ∀ a : R, f (numeratorRingHom a) = φ a := by
  obtain ⟨f, hf⟩ := exists_ore_lift hi
  have h : Subfield.closure (Set.range φ) ≤ f.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, hf a⟩
  rw [hc, top_le_iff, RingHom.fieldRange_eq_top_iff] at h
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, h⟩, hf⟩

end Fractions

theorem LeftOre.unique_equiv (ho : LeftOre R)
    (hi : Function.Injective φ) (hc : Subfield.closure (Set.range φ) = ⊤)
    (hi' : Function.Injective ψ) (hc' : Subfield.closure (Set.range ψ) = ⊤) :
    ∃! f : D ≃+* D', f.toRingHom.comp φ = ψ := by
  let := ho.oreSet.some
  obtain ⟨f, hf⟩ := exists_ore_equiv hi hc
  obtain ⟨g, hg⟩ := exists_ore_equiv hi' hc'
  let e := f.symm.trans g
  have he (a : R) : e (φ a) = ψ a := by
    rw [← hf]
    exact (congrArg g (f.symm_apply_apply _)).trans (hg a)
  refine ⟨e, RingHom.ext he, fun e' he' => ?_⟩
  have hh : e'.toRingHom = e.toRingHom := by
    refine RingHom.eq_of_eqOn_of_field_closure_eq_top hc ?_
    rintro _ ⟨a, rfl⟩
    exact (DFunLike.congr_fun he' a).trans (he a).symm
  exact RingEquiv.ext fun a => DFunLike.congr_fun hh a

theorem LeftOre.denominator (ho : LeftOre R) (hi : Function.Injective φ)
    {x : D} (hx : x ∈ Subfield.closure (Set.range φ)) :
    ∃ a b : R, a ≠ 0 ∧ φ a * x = φ b := by
  let := ho.oreSet.some
  obtain ⟨f, hf⟩ := exists_ore_lift hi
  have h : Subfield.closure (Set.range φ) ≤ f.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, hf a⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (h hx)
  obtain ⟨a, b, ha, he⟩ := exists_left_denominator y
  exact ⟨a, b, ha, by rw [← hf, ← hf b, ← map_mul, he]⟩

theorem LeftOre.common_denominator (ho : LeftOre R) (hi : Function.Injective φ)
    {ι : Type*} (x : ι → D) (s : Finset ι) (hx : ∀ i ∈ s, x i ∈ Subfield.closure (Set.range φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ i ∈ s, φ a * x i ∈ Set.range φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a, ha, h⟩ := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨b, c, hb, he⟩ := ho.denominator hi (hx i (Finset.mem_insert_self _ _))
    obtain ⟨u, v, hu, huv⟩ := ho a b hb
    refine ⟨u * a, mul_ne_zero hu ha, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨v * c, by rw [huv, map_mul, map_mul, mul_assoc, he]⟩
    · obtain ⟨w, hw⟩ := h j hj
      exact ⟨u * w, by rw [map_mul, hw, map_mul, mul_assoc]⟩

end B0194
