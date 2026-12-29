module

public import B0181.Statements.Main
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

noncomputable section

open B0178

namespace B0181

variable {p : ℕ} [Fact p.Prime] {ι κ K : Type} [Field K]

theorem algebraMap_zmod_val [Algebra (ZMod p) K] (a : ZMod p) :
    algebraMap (ZMod p) K a = (a.val : K) := by
  rw [← map_natCast (algebraMap (ZMod p) K), ZMod.natCast_zmod_val]

def multiplierSubgroup (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (x : ι → K) :
    Subgroup ((K ≃ₐ[ZMod p] K) × (ι → (ZMod p)ˣ)) where
  carrier := {g | ∀ i, g.1 (x i) = algebraMap (ZMod p) K (g.2 i) * x i}
  one_mem' := by
    intro i
    change x i = algebraMap (ZMod p) K 1 * x i
    simp
  mul_mem' := by
    intro g h hg hh i
    change g.1 (h.1 (x i)) = algebraMap (ZMod p) K ((g.2 i : ZMod p) * h.2 i) * x i
    rw [hh i, map_mul, AlgEquiv.commutes, hg i, map_mul, mul_left_comm, mul_assoc]
  inv_mem' := by
    intro g hg i
    change g.1.symm (x i) = algebraMap (ZMod p) K (↑(g.2 i)⁻¹ : ZMod p) * x i
    apply g.1.injective
    rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.commutes, hg i, ← mul_assoc,
      ← map_mul, Units.inv_mul, map_one, one_mul]

theorem isCyclic_multiplierSubgroup [Finite K] [Algebra (ZMod p) K] (x : ι → K)
    (hx : ∀ i, x i ≠ 0) : IsCyclic (multiplierSubgroup p x) := by
  apply isCyclic_of_injective ((MonoidHom.fst _ _).comp (multiplierSubgroup p x).subtype)
  intro g h he
  change g.val.1 = h.val.1 at he
  refine Subtype.ext (Prod.ext he ?_)
  funext i
  apply Units.ext
  apply (algebraMap (ZMod p) K).injective
  apply mul_right_cancel₀ (hx i)
  rw [← g.property i, ← h.property i, he]

theorem isCyclic_of_multipliers [Finite K] [CharP K p] (a : κ → ι → (ZMod p)ˣ)
    (σ : κ → K ≃+* K) (x : ι → K) (hx : ∀ i, x i ≠ 0)
    (ha : ∀ j i, σ j (x i) = ((a j i : ZMod p).val : K) * x i) :
    IsCyclic (Subgroup.closure (Set.range a)) := by
  let := ZMod.algebra K p
  let := isCyclic_multiplierSubgroup (p := p) x hx
  let f : multiplierSubgroup p x →* (ι → (ZMod p)ˣ) :=
    (MonoidHom.snd _ _).comp (multiplierSubgroup p x).subtype
  have : IsCyclic f.range := isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  apply Subgroup.isCyclic_of_le (H' := f.range)
  rw [Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  let τ : K ≃ₐ[ZMod p] K :=
    { σ j with
      commutes' := fun c => by
        change σ j (algebraMap (ZMod p) K c) = _
        rw [algebraMap_zmod_val, map_natCast] }
  refine ⟨⟨(τ, a j), ?_⟩, rfl⟩
  intro i
  change σ j (x i) = algebraMap (ZMod p) K (a j i) * x i
  rw [algebraMap_zmod_val, ha]

theorem exists_frobenius_multipliers [Finite ι] (b : ι → (ZMod p)ˣ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (x : ι → L),
      (∀ i, x i ≠ 0) ∧ ∀ i, x i ^ p = ((b i : ZMod p).val : L) * x i := by
  let F := AlgebraicClosure (ZMod p)
  let φ := algebraMap (ZMod p) F
  have hp := (Fact.out : p.Prime).one_lt
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (φ (b i))
    (show 0 < p - 1 by omega)
  let L := IntermediateField.adjoin (ZMod p) (Set.range z)
  have : Finite L := Module.finite_of_finite (ZMod p)
  let x : ι → L := fun i => ⟨z i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  refine ⟨L, inferInstance, inferInstance,
    charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p, x, ?_, ?_⟩
  · intro i hi
    have hzi : z i = 0 := congrArg (fun y : L => (y : F)) hi
    have h := hz i
    rw [hzi, zero_pow (by omega)] at h
    exact (b i).ne_zero (φ.injective (h.symm.trans (map_zero φ).symm))
  · intro i
    apply L.val.injective
    rw [map_pow, map_mul, map_natCast]
    change z i ^ p = ((b i : ZMod p).val : F) * z i
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hp.le]
    rw [pow_succ, hz, ← algebraMap_zmod_val]

theorem exists_powers_of_isCyclic {G : Type} [Group G] [Finite G] (a : κ → G)
    (hc : IsCyclic (Subgroup.closure (Set.range a))) :
    ∃ (b : G) (e : κ → ℕ), ∀ j, b ^ (e j) = a j := by
  let H := Subgroup.closure (Set.range a)
  obtain ⟨b, hb⟩ := IsCyclic.exists_monoid_generator (α := H)
  have ht (j : κ) : ∃ n : ℕ, b.val ^ n = a j := by
    let c : H := ⟨a j, Subgroup.subset_closure (Set.mem_range_self j)⟩
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hb c)
    exact ⟨n, congrArg Subtype.val hn⟩
  choose e he using ht
  exact ⟨b.val, e, he⟩

theorem isCyclic_of_powers {G : Type} [Group G] (a : κ → G) (b : G)
    (h : ∀ j, ∃ n : ℕ, b ^ n = a j) : IsCyclic (Subgroup.closure (Set.range a)) := by
  apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers b)
  rw [Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨n, hn⟩ := h j
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, by rwa [zpow_natCast]⟩

theorem ringAut_pow_mul (σ : K ≃+* K) (x : K) (b : ℕ) (h : σ x = (b : K) * x) (n : ℕ) :
    (σ ^ n) x = (b : K) ^ n * x := by
  induction n with
  | zero => simp [RingAut.one_apply]
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, map_natCast, h, pow_succ, mul_assoc]

theorem multipliers_iff_isCyclic [Finite ι] (a : κ → ι → (ZMod p)ˣ) :
    (∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
      (σ : κ → L ≃+* L) (x : ι → L), (∀ i, x i ≠ 0) ∧
        ∀ j i, σ j (x i) = ((a j i : ZMod p).val : L) * x i) ↔
      IsCyclic (Subgroup.closure (Set.range a)) := by
  constructor
  · rintro ⟨L, _, _, _, σ, x, hx, ha⟩
    exact isCyclic_of_multipliers a σ x hx ha
  · intro hc
    obtain ⟨b, e, he⟩ := exists_powers_of_isCyclic a hc
    obtain ⟨L, _, _, _, x, hx, hb⟩ := exists_frobenius_multipliers b
    let := ZMod.algebra L p
    let τ := frobeniusEquiv L p
    refine ⟨L, inferInstance, inferInstance, inferInstance, fun j => τ ^ e j, x, hx, ?_⟩
    intro j i
    rw [ringAut_pow_mul τ _ _ (hb i), ← he j, Pi.pow_apply, Units.val_pow_eq_pow_val,
      ← algebraMap_zmod_val, ← algebraMap_zmod_val, map_pow]

theorem primeFieldMultipliers :
  ∀ (p : ℕ) [Fact p.Prime] (n m : ℕ) (a : Fin n → Fin m → (ZMod p)ˣ),
    (∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K p)
      (σ : Fin n → K ≃+* K) (x : Fin m → K), (∀ i, x i ≠ 0) ∧
        ∀ j i, σ j (x i) = ((a j i : ZMod p).val : K) * x i) ↔
      IsCyclic (Subgroup.closure (Set.range a)) :=
  fun _ _ _ _ a => multipliers_iff_isCyclic a

end B0181
