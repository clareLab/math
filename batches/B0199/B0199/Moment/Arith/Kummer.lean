module

public import B0199.Moment.Arith.Ramification
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

omit [NumberField F] [IsAlgClosure F L] in
theorem isOpen_ker_of_pChar (χ : PChar p F L) : IsOpen (χ.1.ker : Set Gal(L/F)) := by
  rw [MonoidHom.coe_ker]
  exact χ.2.isOpen_fiber 1

omit [NumberField F] [IsAlgClosure F L] in
theorem pChar_pow_mod (χ : PChar p F L) (σ₀ : Gal(L/F)) (h : χ.1 σ₀ = Multiplicative.ofAdd 1)
    (k : ℕ) : χ.1 (σ₀ ^ k) = Multiplicative.ofAdd (k : ZMod p) := by
  rw [map_pow, h, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] in
theorem pow_apply_mod {N : Subgroup Gal(L/F)} (σ₀ : Gal(L/F)) (hp : σ₀ ^ p ∈ N) {θ : L}
    (hθ : θ ∈ fixedField N) (k : ℕ) : (σ₀ ^ k) θ = (σ₀ ^ (k % p)) θ := by
  conv_lhs => rw [← Nat.mod_add_div k p, pow_add, pow_mul]
  rw [AlgEquiv.mul_apply]
  congr 1
  exact (mem_fixedField_iff N θ).mp hθ _ (pow_mem hp _)

theorem exists_kummer_root (χ : PChar p F L) (K : IntermediateField F L) [FiniteDimensional F K]
    (ζ : L) (hζ : IsPrimitiveRoot ζ p) (hζK : ζ ∈ K) :
    ∃ r : L, r ≠ 0 ∧ r ^ p ∈ K ∧
      ∀ σ ∈ K.fixingSubgroup, σ r = ζ ^ (Multiplicative.toAdd (χ.1 σ)).val * r := by
  classical
  have hp0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases htriv : ∀ σ ∈ K.fixingSubgroup, χ.1 σ = 1
  · refine ⟨1, one_ne_zero, by simp, fun σ hσ => ?_⟩
    rw [htriv σ hσ]
    simp
  push Not at htriv
  obtain ⟨σ₁, hσ₁, hne⟩ := htriv
  set a : ZMod p := Multiplicative.toAdd (χ.1 σ₁) with ha
  have ha0 : a ≠ 0 := by
    intro h
    apply hne
    rw [← ofAdd_toAdd (χ.1 σ₁), ← ha, h, ofAdd_zero]
  set σ₀ := σ₁ ^ (a⁻¹).val with hσ₀
  have hσ₀K : σ₀ ∈ K.fixingSubgroup := pow_mem hσ₁ _
  have hχσ₀ : χ.1 σ₀ = Multiplicative.ofAdd 1 := by
    rw [hσ₀, map_pow, ← ofAdd_toAdd (χ.1 σ₁), ← ha, ← ofAdd_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, inv_mul_cancel₀ ha0]
  set N : Subgroup Gal(L/F) := K.fixingSubgroup ⊓ χ.1.ker with hN
  have hNopen : IsOpen (N : Set Gal(L/F)) :=
    K.fixingSubgroup_isOpen.inter (isOpen_ker_of_pChar χ)
  set M := fixedField N with hM
  have hfixM : M.fixingSubgroup = N := fixingSubgroup_fixedField_of_isOpen N hNopen
  have hσ₀p : σ₀ ^ p ∈ N := by
    refine ⟨pow_mem hσ₀K p, ?_⟩
    change χ.1 (σ₀ ^ p) = 1
    rw [pChar_pow_mod χ σ₀ hχσ₀ p, ZMod.natCast_self, ofAdd_zero]
  have hmem : ∀ σ ∈ K.fixingSubgroup, ∀ k : ℕ,
      (σ₀ ^ k)⁻¹ * ((σ₀ ^ (Multiplicative.toAdd (χ.1 σ)).val)⁻¹ * σ) * σ₀ ^ k ∈ N := by
    intro σ hσ k
    have hK : ∀ g ∈ K.fixingSubgroup, ∀ n : ℕ, g ^ n ∈ K.fixingSubgroup := fun g hg n =>
      Subgroup.pow_mem _ hg n
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hK σ₀ hσ₀K k))
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hK σ₀ hσ₀K _)) hσ)) (hK σ₀ hσ₀K k), ?_⟩
    change χ.1 _ = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, pChar_pow_mod χ σ₀ hχσ₀,
      pChar_pow_mod χ σ₀ hχσ₀, ZMod.natCast_zmod_val, ← ofAdd_toAdd (χ.1 σ)]
    simp only [toAdd_ofAdd, ← ofAdd_neg, ← ofAdd_add]
    rw [show -(k : ZMod p) + (-Multiplicative.toAdd (χ.1 σ) + Multiplicative.toAdd (χ.1 σ)) +
      (k : ZMod p) = 0 by ring, ofAdd_zero]
  have hact : ∀ σ ∈ K.fixingSubgroup, ∀ θ ∈ M, ∀ k : ℕ,
      σ ((σ₀ ^ k) θ) = (σ₀ ^ ((Multiplicative.toAdd (χ.1 σ)).val + k)) θ := by
    intro σ hσ θ hθ k
    set c := (Multiplicative.toAdd (χ.1 σ)).val
    have e : σ * σ₀ ^ k = σ₀ ^ (c + k) * ((σ₀ ^ k)⁻¹ * ((σ₀ ^ c)⁻¹ * σ) * σ₀ ^ k) := by
      rw [pow_add]
      group
    have hfix := (mem_fixedField_iff N θ).mp hθ _ (hmem σ hσ k)
    rw [← AlgEquiv.mul_apply, e, AlgEquiv.mul_apply, hfix]
  let f : ZMod p → (M →* L) := fun i =>
    { toFun := fun m => (σ₀ ^ i.val) (m : L)
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hf : Function.Injective f := by
    intro i j hij
    have hij' : ∀ m : M, (σ₀ ^ i.val) (m : L) = (σ₀ ^ j.val) (m : L) := fun m =>
      DFunLike.congr_fun hij m
    have hg : (σ₀ ^ j.val)⁻¹ * σ₀ ^ i.val ∈ M.fixingSubgroup := by
      rintro ⟨m, hm⟩
      change ((σ₀ ^ j.val)⁻¹ * σ₀ ^ i.val) m = m
      rw [AlgEquiv.mul_apply, hij' ⟨m, hm⟩, ← AlgEquiv.mul_apply, inv_mul_cancel,
        AlgEquiv.one_apply]
    rw [hfixM] at hg
    have hk := hg.2
    change χ.1 _ = 1 at hk
    rw [map_mul, map_inv, pChar_pow_mod χ σ₀ hχσ₀, pChar_pow_mod χ σ₀ hχσ₀,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← ofAdd_neg, ← ofAdd_add] at hk
    have h0 : -j + i = 0 := by
      have := congrArg Multiplicative.toAdd hk
      simpa using this
    linear_combination h0
  have hli := (linearIndependent_monoidHom M L).comp f hf
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Fact.out : p.Prime).ne_zero
  have hsum : (∑ i : ZMod p, (ζ⁻¹ ^ i.val) • (f i : M → L)) ≠ 0 := by
    intro h
    have := (Fintype.linearIndependent_iff.mp hli) (fun i => ζ⁻¹ ^ i.val) h 0
    simp at this
  obtain ⟨θm, hθm⟩ : ∃ m : M, (∑ i : ZMod p, (ζ⁻¹ ^ i.val) • (f i : M → L)) m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hsum (funext hcon)
  set θ : L := (θm : L)
  set r : L := ∑ i : ZMod p, ζ⁻¹ ^ i.val * (σ₀ ^ i.val) θ with hr
  have hr0 : r ≠ 0 := by
    convert hθm using 1
    simp [hr, f, θ, Finset.sum_apply]
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have hu : ζ⁻¹ ^ p = 1 := by rw [inv_pow, hζp, inv_one]
  have hmod : ∀ n : ℕ, ζ⁻¹ ^ (n % p) = ζ⁻¹ ^ n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hu, one_pow, mul_one]
  have hσr : ∀ σ ∈ K.fixingSubgroup, σ r = ζ ^ (Multiplicative.toAdd (χ.1 σ)).val * r := by
    intro σ hσ
    set c : ZMod p := Multiplicative.toAdd (χ.1 σ)
    have hζσ : σ ζ⁻¹ = ζ⁻¹ := by
      rw [map_inv₀]
      congr 1
      exact (mem_fixingSubgroup_iff K σ).mp hσ ζ hζK
    rw [hr, map_sum]
    have step : ∀ i : ZMod p, σ (ζ⁻¹ ^ i.val * (σ₀ ^ i.val) θ) =
        ζ ^ c.val * (ζ⁻¹ ^ (i + c).val * (σ₀ ^ (i + c).val) θ) := by
      intro i
      rw [map_mul, map_pow, hζσ, hact σ hσ θ θm.2 i.val,
        pow_apply_mod σ₀ hσ₀p θm.2 (c.val + i.val), ZMod.val_add, add_comm c.val i.val,
        hmod (i.val + c.val), pow_add, ← mul_assoc, ← mul_assoc,
        mul_comm (ζ ^ c.val) (ζ⁻¹ ^ i.val), mul_assoc (ζ⁻¹ ^ i.val) (ζ ^ c.val), ← mul_pow,
        mul_inv_cancel₀ hζ0, one_pow, mul_one]
    simp_rw [step]
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun i => rfl)
  refine ⟨r, hr0, ?_, hσr⟩
  have hfixed : ∀ σ ∈ K.fixingSubgroup, σ (r ^ p) = r ^ p := by
    intro σ hσ
    rw [map_pow, hσr σ hσ, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζp, one_pow, one_mul]
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact (mem_fixedField_iff _ _).mpr hfixed

end B0199.Moment.Arith
