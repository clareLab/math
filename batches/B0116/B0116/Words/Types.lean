module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0116

open Finset
open scoped Nat

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

def jointType (x y : Fin N → A) (r : A × A) : ℕ := #{i | (x i, y i) = r}

def typeClass (x y : Fin N → A) : Finset (Fin N → A) := {y' | jointType x y' = jointType x y}

def letterCount (x : Fin N → A) (α : A) : ℕ := #{i | x i = α}

theorem mem_typeClass_self (x y : Fin N → A) : y ∈ typeClass x y := by
  simp [typeClass]

theorem typeClass_card_pos (x y : Fin N → A) : 0 < #(typeClass x y) :=
  card_pos.2 ⟨y, mem_typeClass_self x y⟩

theorem typeClass_eq {x y y' : Fin N → A} (h : y' ∈ typeClass x y) :
    typeClass x y' = typeClass x y := by
  simp only [typeClass, mem_filter, mem_univ, true_and] at h
  simp only [typeClass, h]

omit [Fintype A] in
theorem jointType_le (x y : Fin N → A) (r : A × A) : jointType x y r ≤ N := by
  have h := card_filter_le (univ : Finset (Fin N)) fun i => (x i, y i) = r
  rwa [card_univ, Fintype.card_fin] at h

theorem sum_jointType_snd (x y : Fin N → A) (α : A) :
    ∑ β, jointType x y (α, β) = letterCount x α := by
  unfold jointType letterCount
  rw [card_eq_sum_card_fiberwise (f := fun i => y i) (t := univ) (fun i _ => mem_coe.2
    (mem_univ _))]
  refine sum_congr rfl fun β _ => ?_
  congr 1
  ext i
  simp [Prod.ext_iff]

theorem sum_jointType (x y : Fin N → A) : ∑ r, jointType x y r = N := by
  unfold jointType
  rw [← card_eq_sum_card_fiberwise (f := fun i => (x i, y i)) (s := univ) (t := univ)
    (fun i _ => mem_coe.2 (mem_univ _)), card_univ, Fintype.card_fin]

theorem sum_letterCount (x : Fin N → A) : ∑ α, letterCount x α = N := by
  unfold letterCount
  rw [← card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ)
    (fun i _ => mem_coe.2 (mem_univ _)), card_univ, Fintype.card_fin]

theorem card_image_jointType_le (x : Fin N → A) :
    #(univ.image (jointType x)) ≤ (N + 1) ^ (Fintype.card A * Fintype.card A) := by
  have hsub : univ.image (jointType x) ⊆
      Fintype.piFinset fun _ : A × A => range (N + 1) := by
    intro t ht
    rw [mem_image] at ht
    obtain ⟨y, -, rfl⟩ := ht
    rw [Fintype.mem_piFinset]
    exact fun r => mem_range.2 (Nat.lt_succ_of_le (jointType_le x y r))
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_prod]

theorem sum_inv_card_typeClass (x : Fin N → A) :
    ∑ y, (1 : ℝ) / #(typeClass x y) = #(univ.image (jointType x)) := by
  rw [← sum_fiberwise_of_maps_to (g := jointType x) (t := univ.image (jointType x))
    (fun y _ => mem_image_of_mem _ (mem_univ y))]
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨y₀, -, hy₀⟩ := mem_image.1 ht
  have hcard : ∀ y ∈ ({y ∈ univ | jointType x y = t} : Finset (Fin N → A)),
      #(typeClass x y) = #({y ∈ univ | jointType x y = t} : Finset (Fin N → A)) := by
    intro y hy
    rw [mem_filter] at hy
    unfold typeClass
    rw [hy.2]
  rw [sum_congr rfl fun y hy => by rw [hcard y hy], sum_const, nsmul_eq_mul, Nat.cast_one]
  have hpos : (0 : ℝ) < #({y ∈ univ | jointType x y = t} : Finset (Fin N → A)) := by
    exact_mod_cast card_pos.2 ⟨y₀, mem_filter.2 ⟨mem_univ _, hy₀⟩⟩
  field_simp

theorem sum_inv_card_typeClass_le (x : Fin N → A) :
    ∑ y, (1 : ℝ) / #(typeClass x y) ≤ ((N : ℝ) + 1) ^ (Fintype.card A * Fintype.card A) := by
  rw [sum_inv_card_typeClass]
  exact_mod_cast card_image_jointType_le x

theorem card_filter_comp_symm (σ : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] :
    #({i | P (σ.symm i)} : Finset (Fin N)) = #({i | P i} : Finset (Fin N)) := by
  refine card_bij (fun i _ => σ.symm i) (fun i hi => ?_) (fun i _ j _ h => σ.symm.injective h)
    fun j hj => ⟨σ j, ?_, by simp⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi
  · simp only [mem_filter, mem_univ, true_and] at hj ⊢
    simpa using hj

omit [Fintype A] in
theorem jointType_perm (σ : Equiv.Perm (Fin N)) (x y : Fin N → A) :
    jointType (x ∘ σ.symm) (y ∘ σ.symm) = jointType x y := by
  funext r
  exact card_filter_comp_symm σ fun i => (x i, y i) = r

theorem card_typeClass_perm (σ : Equiv.Perm (Fin N)) (x y : Fin N → A) :
    #(typeClass (x ∘ σ.symm) (y ∘ σ.symm)) = #(typeClass x y) := by
  have hc : ∀ z : Fin N → A, (z ∘ σ) ∘ σ.symm = z := fun z => by
    funext i
    simp
  refine card_bij (fun y' _ => y' ∘ σ) (fun y' hy' => ?_) (fun a _ b _ h => ?_)
    fun y' hy' => ⟨y' ∘ σ.symm, ?_, ?_⟩
  · simp only [typeClass, mem_filter, mem_univ, true_and] at hy' ⊢
    rw [← jointType_perm σ x (y' ∘ σ), hc, hy', jointType_perm]
  · funext i
    simpa using congrFun h (σ.symm i)
  · simp only [typeClass, mem_filter, mem_univ, true_and] at hy' ⊢
    rw [jointType_perm, hy', jointType_perm]
  · funext i
    simp

omit [Fintype A] in
theorem exists_perm_of_jointType_eq {x y y' : Fin N → A} (h : jointType x y' = jointType x y) :
    ∃ σ : Equiv.Perm (Fin N), x ∘ σ.symm = x ∧ y ∘ σ.symm = y' := by
  have hcard : ∀ c : A × A, Fintype.card {i // (x i, y' i) = c} =
      Fintype.card {i // (x i, y i) = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun h c
  let τ : Fin N ≃ Fin N := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c)
  have hτ : ∀ i, (x (τ i), y (τ i)) = (x i, y' i) := fun i =>
    Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (hcard c)) i
  refine ⟨τ.symm, funext fun i => ?_, funext fun i => ?_⟩
  · simpa using congrArg Prod.fst (hτ i)
  · simpa using congrArg Prod.snd (hτ i)

def fixingPerms {B : Type*} [DecidableEq B] (f : Fin N → B) : Finset (Equiv.Perm (Fin N)) :=
  {σ | f ∘ σ = f}

theorem card_fixingPerms {B : Type*} [Fintype B] [DecidableEq B] (f : Fin N → B) :
    #(fixingPerms f) = ∏ r, (#({i | f i = r} : Finset (Fin N)))! := by
  have h := DomMulAct.stabilizer_card f
  rw [Fintype.card_subtype] at h
  rw [fixingPerms, h]
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.card_subtype]

theorem card_fixingPerms_eq (x y : Fin N → A) :
    #(fixingPerms x) = #(typeClass x y) * #(fixingPerms fun i => (x i, y i)) := by
  rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin N) => y ∘ σ)
    (t := typeClass x y) ?_]
  · refine sum_const_nat fun y' hy' => ?_
    simp only [typeClass, mem_filter, mem_univ, true_and] at hy'
    obtain ⟨σ₁, hx₁, hy₁⟩ := exists_perm_of_jointType_eq hy'
    have e3 : ∀ j, x (σ₁.symm j) = x j := fun j => congrFun hx₁ j
    have e4 : ∀ j, y (σ₁.symm j) = y' j := fun j => congrFun hy₁ j
    refine card_bij (fun σ _ => σ * σ₁) (fun σ hσ => ?_) (fun a _ b _ h => mul_right_cancel h)
      fun τ hτ => ⟨τ * σ₁⁻¹, ?_, by rw [inv_mul_cancel_right]⟩
    · simp only [fixingPerms, mem_filter, mem_univ, true_and] at hσ ⊢
      have e1 : ∀ j, x (σ j) = x j := fun j => congrFun hσ.1 j
      have e2 : ∀ j, y (σ j) = y' j := fun j => congrFun hσ.2 j
      funext i
      simp only [Function.comp_apply, Equiv.Perm.coe_mul]
      have h1 := e3 (σ₁ i)
      have h2 := e4 (σ₁ i)
      simp only [Equiv.symm_apply_apply] at h1 h2
      rw [e1, e2, ← h2, ← h1]
    · simp only [fixingPerms, mem_filter, mem_univ, true_and] at hτ ⊢
      have e5 : ∀ j, x (τ j) = x j ∧ y (τ j) = y j := fun j => by
        have := congrFun hτ j
        simp only [Function.comp_apply, Prod.mk.injEq] at this
        exact this
      constructor
      · funext i
        simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.inv_def]
        rw [(e5 _).1, e3]
      · funext i
        simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.inv_def]
        rw [(e5 _).2, e4]
  · intro σ hσ
    simp only [fixingPerms, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    simp only [typeClass, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have h := jointType_perm σ.symm x y
    simp only [Equiv.symm_symm] at h
    rw [hσ] at h
    exact h

theorem card_typeClass_mul (x y : Fin N → A) :
    #(typeClass x y) * ∏ r, (jointType x y r)! = ∏ α, (letterCount x α)! := by
  have h := card_fixingPerms_eq x y
  rw [card_fixingPerms, card_fixingPerms] at h
  exact h.symm

end

end B0116
