module

public import B0165.Statements.Main
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace B0165

open Finset

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def additiveForms (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset (K → ZMod 2) :=
  univ.filter fun φ => ∀ a b, φ (a + b) = φ a + φ b

omit [CharP K 2] in
theorem mem_additiveForms {φ : K → ZMod 2} :
    φ ∈ additiveForms K ↔ ∀ a b, φ (a + b) = φ a + φ b := by
  simp [additiveForms]

theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmod_two_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (zmod_two_cases x).resolve_left h

omit [Fintype K] [DecidableEq K] in
theorem add_add_cancel_char_two (a b : K) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem additive_map_zero {φ : K → ZMod 2} (hφ : ∀ a b, φ (a + b) = φ a + φ b) : φ 0 = 0 := by
  have h := hφ 0 0
  rw [add_zero] at h
  have h2 : φ 0 + φ 0 = φ 0 + 0 := by rw [add_zero, ← h]
  exact add_left_cancel h2

omit [DecidableEq K] in
theorem card_fiber_additive {φ : K → ZMod 2} (hφ : ∀ a b, φ (a + b) = φ a + φ b) {t₁ : K}
    (ht₁ : φ t₁ = 1) (i : ZMod 2) :
    2 * (univ.filter fun t => φ t = i).card = Fintype.card K := by
  have heq : (univ.filter fun t => φ t = 0).card = (univ.filter fun t => φ t = 1).card := by
    refine card_nbij' (fun t => t + t₁) (fun t => t + t₁) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      rw [hφ, ht, ht₁, zero_add]
    · intro t ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      rw [hφ, ht, ht₁, zmod_two_add_self]
    · intro t _
      exact add_add_cancel_char_two t t₁
    · intro t _
      exact add_add_cancel_char_two t t₁
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset K))
    (fun t => φ t = 0)
  have hneg : (univ.filter fun t => ¬φ t = 0) = univ.filter fun t => φ t = 1 := by
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact zmod_two_ne_zero
    · intro h
      rw [h]
      decide
  rw [hneg, card_univ] at hsum
  rcases zmod_two_cases i with rfl | rfl
  · omega
  · omega

omit [CharP K 2] in
theorem add_mem_additiveForms {φ ψ : K → ZMod 2} (hφ : φ ∈ additiveForms K)
    (hψ : ψ ∈ additiveForms K) : φ + ψ ∈ additiveForms K := by
  rw [mem_additiveForms] at hφ hψ ⊢
  intro a b
  simp only [Pi.add_apply, hφ, hψ]
  abel

omit [CharP K 2] in
theorem card_additiveForms_fiber {d : K} {ψ : K → ZMod 2} (hψ : ψ ∈ additiveForms K)
    (hψd : ψ d = 1) (i : ZMod 2) :
    2 * ((additiveForms K).filter fun φ => φ d = i).card = (additiveForms K).card := by
  have heq : ((additiveForms K).filter fun φ => φ d = 0).card =
      ((additiveForms K).filter fun φ => φ d = 1).card := by
    refine card_nbij' (fun φ => φ + ψ) (fun φ => φ + ψ) ?_ ?_ ?_ ?_
    · intro φ hφ
      simp only [coe_filter, Set.mem_ofPred_eq] at hφ ⊢
      exact ⟨add_mem_additiveForms hφ.1 hψ, by simp [hφ.2, hψd]⟩
    · intro φ hφ
      simp only [coe_filter, Set.mem_ofPred_eq] at hφ ⊢
      exact ⟨add_mem_additiveForms hφ.1 hψ, by simp [hφ.2, hψd, zmod_two_add_self]⟩
    · intro φ _
      ext t
      simp [add_assoc, zmod_two_add_self]
    · intro φ _
      ext t
      simp [add_assoc, zmod_two_add_self]
  have hsum := card_filter_add_card_filter_not (s := additiveForms K)
    (fun φ : K → ZMod 2 => φ d = 0)
  have hneg : ((additiveForms K).filter fun φ => ¬φ d = 0) =
      (additiveForms K).filter fun φ => φ d = 1 := by
    ext φ
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1, zmod_two_ne_zero h.2⟩
    · intro h
      refine ⟨h.1, ?_⟩
      rw [h.2]
      decide
  rw [hneg] at hsum
  rcases zmod_two_cases i with rfl | rfl
  · omega
  · omega

theorem card_additiveForms : (additiveForms K).card = Fintype.card K := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let e : {φ : K → ZMod 2 // ∀ a b, φ (a + b) = φ a + φ b} ≃ Module.Dual (ZMod 2) K :=
    { toFun := fun φ => (AddMonoidHom.mk' φ.1 φ.2).toZModLinearMap 2
      invFun := fun f => ⟨f, fun a b => f.map_add a b⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }
  let _ : Fintype (Module.Dual (ZMod 2) K) := Fintype.ofEquiv _ e
  have h1 : (additiveForms K).card = Fintype.card (Module.Dual (ZMod 2) K) := by
    rw [← Fintype.card_congr e, Fintype.card_subtype]
    rfl
  rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) K),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := K), Subspace.dual_finrank_eq]

theorem exists_additive_eq_one {d : K} (hd : d ≠ 0) :
    ∃ ψ ∈ additiveForms K, ψ d = 1 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd
  exact ⟨f, mem_additiveForms.2 fun a b => f.map_add a b, hf⟩

theorem two_mul_card_vanishing {d : K} (hd : d ≠ 0) (i : ZMod 2) :
    2 * ((additiveForms K).filter fun φ => φ d = i).card = Fintype.card K := by
  obtain ⟨ψ, hψ, hψd⟩ := exists_additive_eq_one hd
  rw [card_additiveForms_fiber hψ hψd, card_additiveForms]

theorem two_dvd_card : 2 ∣ Fintype.card K :=
  ⟨_, (two_mul_card_vanishing one_ne_zero 0).symm⟩

omit [CharP K 2] in
theorem zero_mem_additiveForms : (0 : K → ZMod 2) ∈ additiveForms K := by
  rw [mem_additiveForms]
  intro a b
  simp

theorem card_binaryForms :
    Fintype.card {φ : K → ZMod 2 // IsBinaryForm φ} = Fintype.card K - 1 := by
  rw [Fintype.card_subtype]
  have h : (univ.filter fun φ : K → ZMod 2 => IsBinaryForm φ) = (additiveForms K).erase 0 := by
    ext φ
    simp [IsBinaryForm, mem_additiveForms, and_comm]
  rw [h, card_erase_of_mem zero_mem_additiveForms, card_additiveForms]

theorem card_binaryForms_vanishing {d : K} (hd : d ≠ 0) :
    (univ.filter fun φ : {φ : K → ZMod 2 // IsBinaryForm φ} => φ.1 d = 0).card =
      Fintype.card K / 2 - 1 := by
  have h2 := two_mul_card_vanishing hd 0
  have h : ((univ.filter fun φ : {φ : K → ZMod 2 // IsBinaryForm φ} => φ.1 d = 0).map
      (Function.Embedding.subtype _)) = ((additiveForms K).filter fun φ => φ d = 0).erase 0 := by
    ext φ
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
      mem_erase, mem_additiveForms]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      exact ⟨ψ.2.2, ψ.2.1, hψ⟩
    · rintro ⟨h0, ha, hd0⟩
      exact ⟨⟨φ, ha, h0⟩, hd0, rfl⟩
  rw [← card_map, h, card_erase_of_mem (by simp [zero_mem_additiveForms])]
  omega

omit [DecidableEq K] in
theorem card_fiber_binaryForm (φ : {φ : K → ZMod 2 // IsBinaryForm φ}) (i : ZMod 2) :
    (univ.filter fun t => φ.1 t = i).card = Fintype.card K / 2 := by
  obtain ⟨t₁, ht₁⟩ : ∃ t, φ.1 t ≠ 0 := by
    by_contra hc
    exact φ.2.2 (funext fun t => by
      by_contra h
      exact hc ⟨t, h⟩)
  have h := card_fiber_additive φ.2.1 (zmod_two_ne_zero ht₁) i
  omega

end

end B0165
