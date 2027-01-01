module

public import B0198.Moment.Arith.PrefixFields
public import B0198.RamifiedCharacters.Arithmetic.BinaryKernelField
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

theorem closure_normal_of_conj {G : Type*} [Group G] (s : Set G)
    (h : ∀ a ∈ s, ∀ g : G, g * a * g⁻¹ ∈ s) : (Subgroup.closure s).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hmap : (Subgroup.closure s).map (MulAut.conj g).toMonoidHom ≤ Subgroup.closure s := by
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha g
  exact hmap (Subgroup.mem_map_of_mem _ hn)

variable {D : Datum}

theorem residualSet_conj {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    ∀ a ∈ {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1}, ∀ g : Gal(D.L/D.F),
      g * a * g⁻¹ ∈ {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1} := by
  intro a ha g y hy
  have hz := rho_mem_lat hT g⁻¹ hy
  obtain ⟨w, hw, hwe⟩ := AddSubgroup.mem_map.mp (ha _ hz)
  refine AddSubgroup.mem_map.mpr ⟨D.ρ g w, rho_mem_lat hT g hw, ?_⟩
  have e1 : D.ρ (g * a * g⁻¹) y = D.ρ g (D.ρ a (D.ρ g⁻¹ y)) := by
    rw [map_mul, map_mul]
    rfl
  have e2 : D.ρ g (D.ρ g⁻¹ y) = y := by
    show (D.ρ g * D.ρ g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change (2 ^ 1 : ℕ) • D.ρ g w = D.ρ (g * a * g⁻¹) y - y
  rw [e1, ← map_nsmul]
  have hwe' : (2 ^ 1 : ℕ) • w = D.ρ a (D.ρ g⁻¹ y) - D.ρ g⁻¹ y := hwe
  rw [hwe', map_sub, e2]

theorem isGalois_residualField {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    IsGalois D.F (residualField D T) := by
  set N := Subgroup.closure {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1}
  have hc : IsClosed (N : Set Gal(D.L/D.F)) :=
    Subgroup.isClosed_of_isOpen _ (isOpen_closure_residual D hT)
  have he : (residualField D T).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, hc⟩
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  rw [he]
  exact closure_normal_of_conj _ (residualSet_conj hT)

theorem exists_injective_residue_coordinates {T : Set (Space D.n)}
    (hT : IsStableLattice D.ρ T) :
    ∃ φ : Residue D T 1 →+ (Fin D.n → ZMod 2), Function.Injective φ := by
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
    rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.coe_natCast]
    norm_num
  have hint : ∀ y : Lat D T, ∀ i, ‖(M.symm (y : Space D.n)) i‖ ≤ 1 := by
    intro y i
    have h0 : (y : Space D.n) ∈ T := mem_of_mem_lat D hT y.2
    have h : (y : Space D.n) ∈ M '' integralPoints D.n := by
      rw [← hM]
      exact h0
    obtain ⟨x, hx, hxy⟩ := h
    rw [← hxy, M.symm_apply_apply]
    exact hx i
  let c : Lat D T → Fin D.n → ℤ_[2] := fun y i => ⟨(M.symm (y : Space D.n)) i, hint y i⟩
  have hc_add : ∀ y z, c (y + z) = c y + c z := by
    intro y z
    funext i
    apply Subtype.ext
    show (M.symm ((y : Space D.n) + z)) i =
      (M.symm (y : Space D.n)) i + (M.symm (z : Space D.n)) i
    rw [map_add]
    rfl
  let φ₀ : Lat D T →+ (Fin D.n → ZMod 2) :=
    AddMonoidHom.mk' (fun y i => PadicInt.toZMod (c y i)) fun y z => by
      funext i
      rw [hc_add]
      exact map_add _ _ _
  have hker : ∀ y : Lat D T, φ₀ y = 0 ↔
      y ∈ (scaled D T 1).addSubgroupOf (Lat D T) := by
    intro y
    rw [AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h0
      have hmem : ∀ i, c y i ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} := by
        intro i
        rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
        exact congrFun h0 i
      choose t ht using fun i => Ideal.mem_span_singleton'.mp (hmem i)
      have htn : ∀ i, ‖(t i : ℚ_[2])‖ ≤ 1 := fun i => (t i).2
      set x' : Space D.n := fun i => (t i : ℚ_[2])
      have hx' : x' ∈ integralPoints D.n := htn
      have hMx : M x' ∈ Lat D T := subset_lat T (by rw [hM]; exact ⟨x', hx', rfl⟩)
      refine AddSubgroup.mem_map.mpr ⟨M x', hMx, ?_⟩
      have hsymm : M.symm (y : Space D.n) = (2 : ℚ_[2]) • x' := by
        funext i
        have h1 : ((c y i : ℤ_[2]) : ℚ_[2]) =
            ((t i * ((2 : ℕ) : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) := by
          rw [ht i]
        rw [PadicInt.coe_mul, PadicInt.coe_natCast] at h1
        change (M.symm (y : Space D.n)) i = 2 * (t i : ℚ_[2])
        rw [show (M.symm (y : Space D.n)) i = ((c y i : ℤ_[2]) : ℚ_[2]) from rfl, h1]
        push_cast
        ring
      have hy : (y : Space D.n) = (2 : ℚ_[2]) • M x' := by
        rw [← map_smul, ← hsymm, M.apply_symm_apply]
      change (2 ^ 1 : ℕ) • M x' = (y : Space D.n)
      rw [hy, pow_one, ← Nat.cast_smul_eq_nsmul ℚ_[2]]
      norm_num
    · intro hy
      obtain ⟨w, hw, hwe⟩ := AddSubgroup.mem_map.mp hy
      funext i
      have h2 : c y i = 2 * c ⟨w, hw⟩ i := by
        apply Subtype.ext
        rw [PadicInt.coe_mul, h2c]
        change (M.symm (y : Space D.n)) i = 2 * (M.symm w) i
        have hwe' : (y : Space D.n) = (2 ^ 1 : ℕ) • w := hwe.symm
        rw [hwe', map_nsmul, pow_one, two_nsmul, Pi.add_apply, two_mul]
      show PadicInt.toZMod (c y i) = 0
      rw [h2, map_mul, map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  let φ : Residue D T 1 →+ (Fin D.n → ZMod 2) :=
    QuotientAddGroup.lift _ φ₀ fun y hy => (hker y).mpr hy
  refine ⟨φ, (injective_iff_map_eq_zero φ).mpr fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (QuotientAddGroup.eq_zero_iff y).mpr ((hker y).mp hx)

end B0198.Moment.Arith
