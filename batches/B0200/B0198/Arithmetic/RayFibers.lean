module

public import B0198.Arithmetic.RayPartition
public import B0198.Arithmetic.LocalDensity

@[expose] public section

namespace B0198.Arithmetic

open Finset Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

theorem representative_classOfIdeal {m I : IntegralIdeal K} (hi : IsCoprime I.val m.val) :
    rayEquivalent m I (representative (classOfIdeal m I hi)) := by
  rw [← classOfIdeal_eq hi (representative_coprime _), classOfIdeal_rep]

variable [Fintype (RayClass (finiteModulus S))]

noncomputable def rayFiber (hS : outsidePrincipal S) (z : CosetGroup (localUnits S)) :
    Finset (RayClass (finiteModulus S)) :=
  univ.filter fun c => rayLocalization hS (representative c) = z

theorem mem_rayFiber (hS : outsidePrincipal S) (z : CosetGroup (localUnits S))
    (c : RayClass (finiteModulus S)) :
    c ∈ rayFiber hS z ↔ rayLocalization hS (representative c) = z := by
  simp [rayFiber]

theorem rayFiber_nonempty (hS : outsidePrincipal S) (z : CosetGroup (localUnits S)) :
    (rayFiber hS z).Nonempty := by
  obtain ⟨I, _, hi, he⟩ := rayLocalization_surjective hS z
  have hc : IsCoprime I.val (finiteModulus S).val := hi
  refine ⟨classOfIdeal _ I hc, (mem_rayFiber _ _ _).mpr ?_⟩
  exact (rayLocalization_eq hS (representative_classOfIdeal hc)).symm.trans he

theorem rayFiber_card_le (hS : outsidePrincipal S) (z w : CosetGroup (localUnits S)) :
    (rayFiber hS z).card ≤ (rayFiber hS w).card := by
  obtain ⟨I, _, hi, he⟩ := rayLocalization_surjective hS (z⁻¹ * w)
  have hc : IsCoprime I.val (finiteModulus S).val := hi
  refine card_le_card_of_injOn (mulRayClass hc) ?_ (mulRayClass_injective hc).injOn
  intro c h
  have h' := (mem_rayFiber hS z c).mp h
  apply (mem_rayFiber _ _ _).mpr
  have hr := representative_classOfIdeal (I := representative c * I)
    ((representative_coprime c).mul_left hc)
  exact (rayLocalization_eq hS hr).symm.trans (by rw [map_mul, h', he, mul_inv_cancel_left])

theorem idealsWithLocalClass_eq (hS : outsidePrincipal S) (ξ : LocalClasses S) (Y : ℝ) :
    idealsWithLocalClass hS ξ Y =
      (rayFiber hS (cosetHom (localUnits S) ξ)).biUnion
        (rayIdeals (fun I => Squarefree I.val) Y) := by
  ext I
  rw [idealsWithLocalClass, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hy, ⟨hs, hi⟩, he⟩
    have hc : IsCoprime I.val (finiteModulus S).val := hi
    have hr := representative_classOfIdeal hc
    exact ⟨classOfIdeal _ I hc, (mem_rayFiber _ _ _).mpr
      ((rayLocalization_eq hS hr).symm.trans he), mem_filter.mpr ⟨hy, hs, hr⟩⟩
  · rintro ⟨c, hc, hi⟩
    obtain ⟨hy, hs, hr⟩ := mem_filter.mp hi
    exact ⟨hy, ⟨hs, hr.coprime (representative_coprime c)⟩,
      (rayLocalization_eq hS hr).trans ((mem_rayFiber _ _ _).mp hc)⟩

omit [Fintype (RayClass (finiteModulus S))] in
theorem idealsWithLocalClass_limit (hS : outsidePrincipal S) {c : ℝ} (hc : 0 < c)
    (hl : ∀ I : IntegralIdeal K, IsCoprime I.val (finiteModulus S).val →
      Tendsto (fun Y => rayCount (finiteModulus S) I (fun J => Squarefree J.val) Y / Y)
        atTop (𝓝 c)) :
    ∃ d : ℝ, 0 < d ∧ ∀ ξ : LocalClasses S,
      Tendsto (fun Y => ((idealsWithLocalClass hS ξ Y).card : ℝ) / Y) atTop (𝓝 d) := by
  let := rayClass_finite_of_limit hc hl
  let := Fintype.ofFinite (RayClass (finiteModulus S))
  refine ⟨(rayFiber hS 1).card * c,
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr (rayFiber_nonempty hS 1))) hc, fun ξ => ?_⟩
  let z := cosetHom (localUnits S) ξ
  have he := le_antisymm (rayFiber_card_le hS 1 z) (rayFiber_card_le hS z 1)
  simp_rw [idealsWithLocalClass_eq, he]
  exact ray_count_sum_limit hl (rayFiber hS z)

universe u

theorem localMass_of_rayClassCount (h : Statements.RayClassCount.{u}) :
    Statements.LocalMass.{u} := by
  intro K _ _
  refine ⟨finiteDiscriminantSublevels K, fun S => ⟨finiteLocalClasses K S, ?_⟩⟩
  intro Ω hΩ
  refine localMass_of_ideal_limit ?_ Ω hΩ
  intro T hT _
  obtain ⟨_, c, _, _, hc, _, hl⟩ := h K (finiteModulus T)
  exact idealsWithLocalClass_limit hT hc fun J hj => (hl J hj).2

end B0198.Arithmetic
