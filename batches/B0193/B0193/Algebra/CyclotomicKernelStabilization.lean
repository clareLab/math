module

public import B0193.Algebra.CyclotomicGrowth

public section

namespace B0193

open Submodule

theorem cyclotomic_kernel_stabilization : Statements.CyclotomicKernelStabilization := by
  intro p n m hp M Y _ _ _ _ _ _ _ _ _ _ _ J h S I t hy hf ht
  obtain ⟨e⟩ := h
  obtain ⟨hn, hm⟩ := lt_min_iff.mp ht
  let U := I • (⊤ : Submodule S J)
  have : Module.Finite S J := .of_fg (IsNoetherian.noetherian _)
  obtain ⟨hu, he⟩ := card_quotient_smul J I
  have hz : ∃ z : Fin (p ^ 0) → Y, ∀ y : Y, ∃ i x u, y = z i + e x + p • u := by
    refine ⟨fun _ => 0, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨⟨0, by simp⟩, x, 0, by simp⟩
  obtain ⟨hU, _, hV, _⟩ := norm_image_comparison p n m 0 J Y e.toAddMonoidHom hz hu hn
    (by simpa only [zero_add] using hm)
  have hY : multiples p S Y = ⊥ := hV.symm.trans hy
  have hpJ : multiples p S J = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.smul_le.mpr
    intro a ha x _
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [Submodule.mem_bot, mul_smul, Nat.cast_smul_eq_nsmul]
    apply e.injective
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul S]
    exact (show (p : S) • e (r • x) ∈ (⊥ : Submodule S Y) by
      rw [← hY]
      exact smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top)
  have project (A : Ideal S) (hA : A • (⊤ : Submodule S J) = ⊥) : A • J = ⊥ := by
    have H := congrArg (Submodule.map J.subtype) hA
    rw [map_smul'', Submodule.map_top, range_subtype, Submodule.map_bot] at H
    exact H
  have hi : I • J = ⊥ := project I (hU.trans hpJ)
  let b := ((I • J).quotEquivOfEqBot hi).toEquiv
  refine ⟨project _ hpJ, hi, Finite.of_equiv _ b, ?_⟩
  have hc : Nat.card (J ⧸ U) = p ^ t := by
    change Nat.card (J ⧸ U) = p ^ quotientRank p U
    have : Finite (J ⧸ (U ⊔ multiples p S J)) := finite_quotient_of_le le_sup_left
    rw [← card_reduction p U, hpJ, sup_bot_eq]
  rw [← Nat.card_congr b, ← he, ← hc]

end B0193
