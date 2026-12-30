module

public import B0193.Algebra.TraceProjection
public import B0193.Algebra.NormProduct

public section

namespace B0193

open Submodule

theorem trace_criterion : Statements.TraceCriterion := by
  intro p n₀ r s hp Y _ _ _ J hr hs hf hj
  let R := Series p 1
  have vanish (a : ℕ) (ha : n₀ ≤ a) (hz : J a = ⊥) (n : ℕ) (hn : a ≤ n) :
      J n = ⊥ := by
    induction n, hn using Nat.le_induction with
    | base => exact hz
    | succ i hi ih => rw [hj i (ha.trans hi), ih, Submodule.smul_bot]
  have ht (a : ℕ) (ha : n₀ ≤ a) (h : traceCondition p a r s J) :
      ∀ n ≥ a + r + s, J n = ⊥ := by
    obtain ⟨hl, he⟩ := h
    apply vanish (a + r + s) (by omega)
    have : Module.Finite R (J a) := .of_fg (IsNoetherian.noetherian _)
    have hk : J (a + r + s) =
        Ideal.span {normProduct p a r * normProduct p (a + r) s} • J a := by
      rw [relation_norm_product p n₀ J hj (a + r) (by omega) s,
        relation_norm_product p n₀ J hj a ha r, mul_comm,
        ← Ideal.span_singleton_mul_span_singleton, Submodule.mul_smul]
    exact trace_projection_zero _ _ _ _ _ (norm_product_mem p a r hr)
      (norm_product_mem p (a + r) s hs) (norm_product_sub_dvd p a r s) hk hl he
  refine ⟨⟨?_, ?_⟩, ht⟩
  · intro hfin
    have hu := norm_stabilization p Y J ⊥ n₀ hf hj
    obtain ⟨a, ha, he⟩ := hu.1.mp (
      Finite.of_surjective _ (⊥ : Submodule R Y).mkQ_surjective)
    have hzero := eq_bot_iff.mpr ((hu.2 a ha).mp he)
    have hlast := vanish a ha hzero (a + r + s) (by omega)
    refine ⟨a, ha, ?_⟩
    have hl : J (a + r + s) ≤ J a := by rw [hlast, hzero]
    refine ⟨hl, ?_⟩
    let B := LinearMap.ker (Submodule.factor hl)
    have hz (x : B) : x = 0 := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (J (a + r + s)).mkQ_surjective x.val
      have hy' : y ∈ J a := (Submodule.Quotient.mk_eq_zero (J a)).mp (by
        change Submodule.factor hl ((J (a + r + s)).mkQ y) = 0
        rw [hy]
        exact x.property)
      rw [hzero] at hy'
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [hlast]; exact hy')
    exact le_antisymm (fun x _ => by rw [hz x]; exact zero_mem _)
      (fun x _ => by rw [hz x]; exact zero_mem _)
  · rintro ⟨a, ha, he⟩
    have hu := hf (a + r + s) (by omega)
    exact Finite.of_equiv _ ((J (a + r + s)).quotEquivOfEqBot
      (ht a ha he _ le_rfl)).toEquiv

end B0193
