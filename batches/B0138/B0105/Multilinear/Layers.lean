module

public import B0105.Multilinear.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace B0105

open Finset Function
open scoped Classical

variable {K : Type*} [Field K]

theorem exists_ker_ne_zero_of_notMem_span {U : Type*} [AddCommGroup U] [Module K U] {m : ℕ}
    (ψ : Fin m → U →ₗ[K] K) {φ : U →ₗ[K] K} (h : φ ∉ Submodule.span K (Set.range ψ)) :
    ∃ z, (∀ j, ψ j z = 0) ∧ φ z ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (mem_span_of_iInf_ker_le_ker fun z hz =>
    LinearMap.mem_ker.2 (hc z fun j => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hz j)))

theorem exists_ker_two_ne_zero_of_notMem_span {U : Type*} [AddCommGroup U] [Module K U] {m : ℕ}
    (ψ : Fin m → U →ₗ[K] K) {φ₁ φ₂ : U →ₗ[K] K} (h₁ : φ₁ ∉ Submodule.span K (Set.range ψ))
    (h₂ : φ₂ ∉ Submodule.span K (Set.range ψ)) :
    ∃ z, (∀ j, ψ j z = 0) ∧ φ₁ z ≠ 0 ∧ φ₂ z ≠ 0 := by
  obtain ⟨z₁, hz₁, h1⟩ := exists_ker_ne_zero_of_notMem_span ψ h₁
  obtain ⟨z₂, hz₂, h2⟩ := exists_ker_ne_zero_of_notMem_span ψ h₂
  by_cases a : φ₂ z₁ = 0
  · by_cases b : φ₁ z₂ = 0
    · exact ⟨z₁ + z₂, fun j => by rw [map_add, hz₁, hz₂, add_zero],
        by rwa [map_add, b, add_zero], by rwa [map_add, a, zero_add]⟩
    · exact ⟨z₂, hz₂, b, h2⟩
  · exact ⟨z₁, hz₁, h1, a⟩

variable {ι V : Type*}

def Adjacent (x y : ι → V) : Prop := ∃ c, ∀ i ≠ c, x i = y i

def IsConnectedSet (Y : Set (ι → V)) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) x y

theorem adjacent_update [DecidableEq ι] (x : ι → V) (c : ι) (t : V) : Adjacent x (update x c t) :=
  ⟨c, fun _ hi => (update_of_ne hi _ _).symm⟩

variable [Fintype K] [DecidableEq ι] [AddCommGroup V] [Module K V] [Fintype V]

theorem card_le_card_ker_mul {R : ℕ} (Φ : V →ₗ[K] (Fin R → K)) :
    Fintype.card V ≤ Nat.card (Φ.toAddMonoidHom.ker) * Fintype.card K ^ R := by
  rw [← Nat.card_eq_fintype_card, ← AddSubgroup.card_ker_mul_card_range Φ.toAddMonoidHom]
  refine Nat.mul_le_mul_left _ ?_
  calc Nat.card Φ.toAddMonoidHom.range ≤ Nat.card (Fin R → K) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = Fintype.card K ^ R := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem card_le_card_solutions_mul {R : ℕ} (g : Fin R → V → K) (φ : Fin R → V →ₗ[K] K)
    (hφ : ∀ j t, g j t = g j 0 + φ j t) (t₀ : V) :
    Fintype.card V ≤ #{t | ∀ j, g j t = g j t₀} * Fintype.card K ^ R := by
  let Φ : V →ₗ[K] (Fin R → K) := LinearMap.pi φ
  refine (card_le_card_ker_mul Φ).trans (Nat.mul_le_mul_right _ ?_)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun k => ⟨t₀ + k.1, ?_⟩) fun k k' h => ?_
  · have hk : ∀ j, φ j k.1 = 0 := fun j =>
      congr_fun (AddMonoidHom.mem_ker.1 k.2) j
    simp only [mem_filter, mem_univ, true_and]
    intro j
    rw [hφ j (t₀ + k.1), hφ j t₀, map_add, hk j, add_zero]
  · exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))

variable [Fintype ι]

theorem card_component_layer_aux {S : Finset ι} {R : ℕ} (f : Fin R → (ι → V) → K)
    (hf : ∀ j, IsMultiaffine K S (f j)) (x₀ : ι → V) (L : Set (ι → V))
    (hL : L = {x | (∀ i ∉ S, x i = x₀ i) ∧ ∀ j, f j x = f j x₀}) :
    ∀ T ⊆ S, Fintype.card V ^ T.card ≤ Fintype.card K ^ (T.card * R) *
      #{x | (∀ i ∉ T, x i = x₀ i) ∧ x ∈ L ∧
        Relation.ReflTransGen (fun a b => a ∈ L ∧ b ∈ L ∧ Adjacent a b) x₀ x} := by
  have hx₀ : x₀ ∈ L := by
    rw [hL]
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    rw [card_empty, pow_zero, zero_mul, pow_zero, one_mul]
    exact card_pos.2 ⟨x₀, mem_filter.2 ⟨mem_univ _, fun _ _ => rfl, hx₀,
      Relation.ReflTransGen.refl⟩⟩
  | insert s T hsT ih =>
    intro hTS
    have hs : s ∈ S := hTS (mem_insert_self s T)
    set Y := (univ : Finset (ι → V)).filter fun x => (∀ i ∉ T, x i = x₀ i) ∧ x ∈ L ∧
      Relation.ReflTransGen (fun a b => a ∈ L ∧ b ∈ L ∧ Adjacent a b) x₀ x with hY
    set Y' := (univ : Finset (ι → V)).filter fun x => (∀ i ∉ insert s T, x i = x₀ i) ∧ x ∈ L ∧
      Relation.ReflTransGen (fun a b => a ∈ L ∧ b ∈ L ∧ Adjacent a b) x₀ x with hY'
    have hfib : ∀ y ∈ Y, Fintype.card V ≤
        #{t | ∀ j, f j (update y s t) = f j (update y s (y s))} * Fintype.card K ^ R := by
      intro y _
      have hφ : ∀ j, ∃ φ : V →ₗ[K] K, ∀ t, f j (update y s t) = f j (update y s 0) + φ t :=
        fun j => (hf j).2 s hs y
      choose φ hφ using hφ
      exact card_le_card_solutions_mul (fun j t => f j (update y s t)) φ (fun j t => hφ j t)
        (y s)
    have hinj : (Y.sigma fun y => (univ : Finset V).filter fun t =>
        ∀ j, f j (update y s t) = f j (update y s (y s))).card ≤ Y'.card := by
      refine card_le_card_of_injOn (fun p => update p.1 s p.2) (fun p hp => ?_) ?_
      · obtain ⟨hy, ht⟩ := mem_sigma.1 hp
        obtain ⟨hy0, hyL, hyc⟩ := (mem_filter.1 hy).2
        have ht' := (mem_filter.1 ht).2
        rw [update_eq_self] at ht'
        have hyL' := hyL
        rw [hL] at hyL'
        have hzL : update p.1 s p.2 ∈ L := by
          rw [hL]
          refine ⟨fun i hi => ?_, fun j => (ht' j).trans (hyL'.2 j)⟩
          rw [update_of_ne (fun h : i = s => hi (h ▸ hs))]
          exact hyL'.1 i hi
        refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_, hzL,
          hyc.tail ⟨hyL, hzL, adjacent_update _ _ _⟩⟩
        dsimp only
        rw [update_of_ne (fun h : i = s => hi (h ▸ mem_insert_self s T))]
        exact hy0 i fun h => hi (mem_insert_of_mem h)
      · intro p hp p' hp' h
        obtain ⟨hy, -⟩ := mem_sigma.1 hp
        obtain ⟨hy', -⟩ := mem_sigma.1 hp'
        have h1 : p.1 s = p'.1 s := by
          rw [(mem_filter.1 hy).2.1 s hsT, (mem_filter.1 hy').2.1 s hsT]
        have h2 : p.2 = p'.2 := by
          have := congr_fun h s
          simpa only [update_self] using this
        have h3 : p.1 = p'.1 := by
          funext i
          by_cases his : i = s
          · subst his
            exact h1
          · have := congr_fun h i
            simpa only [update_of_ne his] using this
        exact Sigma.ext h3 (heq_of_eq h2)
    rw [card_sigma] at hinj
    have key : Fintype.card V ^ T.card * Fintype.card V ≤
        Fintype.card K ^ (T.card * R) * Fintype.card K ^ R * Y'.card := calc
      Fintype.card V ^ T.card * Fintype.card V ≤
          Fintype.card K ^ (T.card * R) * Y.card * Fintype.card V :=
          Nat.mul_le_mul_right _ (ih ((subset_insert s T).trans hTS))
      _ = Fintype.card K ^ (T.card * R) * ∑ _y ∈ Y, Fintype.card V := by
          rw [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ Fintype.card K ^ (T.card * R) * ∑ y ∈ Y,
            #{t | ∀ j, f j (update y s t) = f j (update y s (y s))} * Fintype.card K ^ R :=
          Nat.mul_le_mul_left _ (sum_le_sum hfib)
      _ = Fintype.card K ^ (T.card * R) * Fintype.card K ^ R * ∑ y ∈ Y,
            #{t | ∀ j, f j (update y s t) = f j (update y s (y s))} := by
          rw [← sum_mul]
          ring
      _ ≤ Fintype.card K ^ (T.card * R) * Fintype.card K ^ R * Y'.card :=
          Nat.mul_le_mul_left _ hinj
    calc Fintype.card V ^ (insert s T).card = Fintype.card V ^ T.card * Fintype.card V := by
          rw [card_insert_of_notMem hsT, pow_succ]
      _ ≤ _ := key
      _ = Fintype.card K ^ ((insert s T).card * R) * Y'.card := by
          rw [card_insert_of_notMem hsT, add_mul, one_mul, pow_add]

theorem card_component_layer {S : Finset ι} {R : ℕ} (f : Fin R → (ι → V) → K)
    (hf : ∀ j, IsMultiaffine K S (f j)) (x₀ : ι → V) :
    Fintype.card V ^ S.card ≤ Fintype.card K ^ (S.card * R) *
      #{x | x ∈ {y | (∀ i ∉ S, y i = x₀ i) ∧ ∀ j, f j y = f j x₀} ∧
        Relation.ReflTransGen (fun a b => a ∈ {y | (∀ i ∉ S, y i = x₀ i) ∧ ∀ j, f j y = f j x₀} ∧
          b ∈ {y | (∀ i ∉ S, y i = x₀ i) ∧ ∀ j, f j y = f j x₀} ∧ Adjacent a b) x₀ x} := by
  refine (card_component_layer_aux f hf x₀ _ rfl S subset_rfl).trans
    (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact ⟨hx.2.1, hx.2.2⟩

end B0105
