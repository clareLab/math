module

public import B0183.LinearAlgebra.SeparatingVector

@[expose] public section

open B0176 B0183

namespace B0188

open LinearMap Module

universe u v w z s

variable {k : Type u} [Field k] {D : Type v} [AddCommGroup D] [Module k D]
  [FiniteDimensional k D] {E : Type w} [AddCommGroup E] [Module k E]
  {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {Y : Type s} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  (W : Submodule k V) (S : D →ₗ[k] Y) (T : E →ₗ[k] D →ₗ[k] V) (t : ℕ)

theorem exists_block_relation
    (L : (Fin t → E) → Submodule k (V × (Fin t → Y)))
    (hm : ∀ (z : Fin t → E) (w : W) (d : Fin t → D),
      (w.val + ∑ i, T (z i) (d i), fun i => S (d i)) ∈ L z)
    (hl : ∀ z, finrank k (L z) < finrank k W + t * finrank k D) :
    ∃ d ≠ (0 : D), S d = 0 ∧ finrank k (range (W.mkQ ∘ₗ T.flip d)) ≤
      finrank k D * finrank k D + t * finrank k D := by
  let U : E →ₗ[k] ker S →ₗ[k] (V ⧸ W) :=
    { toFun := fun x => W.mkQ ∘ₗ T x ∘ₗ (ker S).subtype
      map_add' := fun x y => by ext; simp
      map_smul' := fun a x => by ext; simp }
  by_contra! h
  have hd := (ker S).finrank_le
  obtain ⟨z, hz⟩ := exists_separating_family U t fun d hne =>
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hd hd) (Nat.mul_le_mul_left t hd))
      (h d.val (fun he => hne (Subtype.ext he)) (mem_ker.mp d.property))
  let F : (W × (Fin t → D)) →ₗ[k] (V × (Fin t → Y)) :=
    { toFun := fun x => (x.1.val + ∑ i, T (z i) (x.2 i), fun i => S (x.2 i))
      map_add' := fun x y => by
        apply Prod.ext
        · simp [Finset.sum_add_distrib, add_add_add_comm]
        · funext i; simp
      map_smul' := fun a x => by
        apply Prod.ext
        · simp [smul_add, Finset.smul_sum]
        · funext i; simp }
  have hi : Function.Injective F := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h0 : ∀ i, x.2 i ∈ ker S :=
      fun i => mem_ker.mpr (congrFun (congrArg Prod.snd hx) i)
    let d := fun i => (⟨x.2 i, h0 i⟩ : ker S)
    have he : x.1.val + ∑ i, T (z i) (x.2 i) = 0 := congrArg Prod.fst hx
    have h₁ : d = 0 := by
      apply hz
      have hh := congrArg W.mkQ he
      rw [map_add, map_sum, map_zero, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero W).mpr x.1.property, zero_add] at hh
      exact hh
    have h₂ : x.2 = 0 := funext fun i => congrArg (fun y : ker S => y.val) (congrFun h₁ i)
    simp only [h₂, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at he
    exact Prod.ext (Subtype.ext he) h₂
  have hh := LinearMap.finrank_le_finrank_of_injective
    (f := F.codRestrict (L z) (fun x => hm z x.1 x.2))
    (fun x y hxy => hi (congrArg (fun a : L z => a.val) hxy))
  apply (hl z).not_ge
  simpa [Module.finrank_prod, Module.finrank_pi_fintype] using hh

end B0188
