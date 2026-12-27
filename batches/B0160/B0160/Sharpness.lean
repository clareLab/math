module

public import B0160.Main
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Nat.Factors
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0160

open Statements

universe u v

theorem exists_prime_dvd_not_isUnit {S : Type*} [CommRing S] {n : ℕ} (hn0 : n ≠ 0)
    (hn : ¬ IsUnit (n : S)) : ∃ p, p.Prime ∧ p ∣ n ∧ ¬ IsUnit (p : S) := by
  by_contra h
  push Not at h
  apply hn
  rw [← Nat.prod_primeFactorsList hn0, Nat.cast_list_prod]
  refine List.prod_isUnit fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

theorem exists_ne_zero_nsmul_eq_zero {S : Type*} [CommRing S] [Finite S] {p : ℕ}
    (hp : ¬ IsUnit (p : S)) : ∃ s : S, s ≠ 0 ∧ p • s = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective fun s : S => (p : S) * s := by
    intro a b hab
    have hab' : (p : S) * a = p * b := hab
    by_contra hne
    exact h (a - b) (sub_ne_zero.2 hne) (by rw [nsmul_eq_mul, mul_sub, hab', sub_self])
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.1 hinj 1
  exact hp (IsUnit.of_mul_eq_one t ht)

theorem exists_linearMap_eq_one {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {v : M}
    (hv : v ≠ 0) : ∃ f : M →ₗ[K] K, f v = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K M, φ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 hall)
  exact ⟨(φ v)⁻¹ • φ, by simp [inv_mul_cancel₀ hφ]⟩

theorem exists_addMonoidHom_zmod_eq_one {H : Type*} [AddCommGroup H] [Finite H] {p : ℕ}
    [hp : Fact p.Prime] (hpH : p ∣ Nat.card H) : ∃ (f : H →+ ZMod p) (x : H), f x = 1 := by
  classical
  have := Fintype.ofFinite H
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card (G := H) p
    (by rwa [← Nat.card_eq_fintype_card])
  set K : AddSubgroup H := (nsmulAddMonoidHom p : H →+ H).range with hK
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective (nsmulAddMonoidHom p : H →+ H) := fun z =>
      AddMonoidHom.mem_range.1 (hall z)
    have hinj := Finite.injective_iff_surjective.2 hsurj
    have h1 : (nsmulAddMonoidHom p : H →+ H) y = (nsmulAddMonoidHom p : H →+ H) 0 := by
      rw [nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, ← hy, addOrderOf_nsmul_eq_zero,
        smul_zero]
    have hy0 : y = 0 := hinj h1
    rw [hy0, addOrderOf_zero] at hy
    exact hp.out.one_lt.ne hy
  let _ : Module (ZMod p) (H ⧸ K) :=
    QuotientAddGroup.zmodModule fun z => AddMonoidHom.mem_range.2 ⟨z, rfl⟩
  have hq : (QuotientAddGroup.mk x : H ⧸ K) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨f, hf⟩ := exists_linearMap_eq_one (K := ZMod p) hq
  exact ⟨f.toAddMonoidHom.comp (QuotientAddGroup.mk' K), x, hf⟩

theorem nonzero_additive_of_nonunit_order :
    ∀ (G : Type u) [Group G] [Finite G] (S : Type v) [CommRing S] [Finite S],
      ¬ IsUnit (Nat.card (Group.Abelianization G) : S) →
        ∃ F : G → Matrix (Fin 1) (Fin 1) S, (∀ x y, F (x * y) = F x + F y) ∧
          ∃ x, 0 < logImage (F x) := by
  intro G _ _ S _ _ hS
  have h0 : Nat.card (Group.Abelianization G) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨p, hp, hpn, hpS⟩ := exists_prime_dvd_not_isUnit h0 hS
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, hps⟩ := exists_ne_zero_nsmul_eq_zero hpS
  obtain ⟨f, x₀, hx₀⟩ :=
    exists_addMonoidHom_zmod_eq_one (H := Additive (Group.Abelianization G)) hpn
  let μ : ZMod p →+ S := ZMod.lift p ⟨zmultiplesHom S s, by simpa [nsmul_eq_mul] using hps⟩
  have hμ : μ 1 = s := by
    rw [← Int.cast_one, ZMod.lift_coe]
    simp
  let F : G → Matrix (Fin 1) (Fin 1) S := fun x =>
    Matrix.of fun _ _ => μ (f (Additive.ofMul (Group.Abelianization.of x)))
  refine ⟨F, fun x y => ?_, ?_⟩
  · ext i j
    simp [F, map_mul, ofMul_mul, map_add]
  · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul x₀)
    refine ⟨g, ?_⟩
    have hFg : F g = Matrix.of fun _ _ => s := by
      ext i j
      simp only [F, Matrix.of_apply]
      rw [show Group.Abelianization.of g = Additive.toMul x₀ from hg]
      simp [hx₀, hμ]
    rw [hFg, logImage_eq]
    apply Real.log_pos
    have : Nontrivial (Set.range (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => s).mulVec) := by
      refine ⟨⟨⟨_, 0, rfl⟩, ⟨_, fun _ => 1, rfl⟩, fun h => ?_⟩⟩
      have h' := congrFun (congrArg Subtype.val h) 0
      apply hs
      simpa [Matrix.mulVec, dotProduct] using h'.symm
    exact_mod_cast Finite.one_lt_card

end B0160
