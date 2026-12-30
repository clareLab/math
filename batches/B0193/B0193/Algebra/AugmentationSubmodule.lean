module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

open Submodule

theorem augmentation_submodule : Statements.AugmentationSubmodule := by
  intro p d hp R M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hc ι v r hv D
  let N := Ideal.span (Set.range fun i => r i - 1) • (⊤ : Submodule R M)
  have hn : IsClosed (N : Set M) := (isCompact_of_fg (IsNoetherian.noetherian N)).isClosed
  have ha (u w : Fin d → PadicInt p)
      (hu : ∀ x : M, ρ (.ofAdd u) x - x ∈ N)
      (hw : ∀ x : M, ρ (.ofAdd w) x - x ∈ N) (x : M) :
      ρ (.ofAdd (u + w)) x - x ∈ N := by
    rw [ofAdd_add, map_mul, mul_apply_eq_comp]
    simpa only [sub_add_sub_cancel] using N.add_mem (hu (ρ (.ofAdd w) x)) (hw x)
  have he : D = N.restrictScalars (PadicInt p) := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨u, hu, x, rfl⟩
      change ρ (.ofAdd u) x - x ∈ N
      induction hu using Submodule.span_induction generalizing x with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        rw [hv, ← one_smul R x, ← mul_smul, mul_one, ← sub_smul]
        exact smul_mem_smul (Ideal.subset_span (Set.mem_range_self i)) mem_top
      | zero => simp
      | add u w _ _ hu hw => exact ha u w hu hw x
      | smul a u _ hu =>
        refine PadicInt.denseRange_natCast.induction_on a ?_ ?_
        · exact hn.preimage ((hc.comp
            ((continuous_id.smul continuous_const).prodMk continuous_const)).sub continuous_const)
        · intro n
          rw [Nat.cast_smul_eq_nsmul]
          induction n generalizing x with
          | zero => simp
          | succ n ih =>
            rw [succ_nsmul]
            exact ha _ _ ih hu x
    · intro z hz
      change z ∈ N at hz
      refine smul_induction_on hz ?_ (fun _ _ => D.add_mem)
      intro t ht x hx
      clear hx
      change t ∈ span R (Set.range fun i => r i - 1) at ht
      induction ht using Submodule.span_induction generalizing x with
      | mem t ht =>
        obtain ⟨i, rfl⟩ := ht
        exact subset_span ⟨v i, subset_span (Set.mem_range_self i), x,
          by rw [hv, sub_smul, one_smul]⟩
      | zero => simp
      | add a b _ _ ha hb =>
        rw [add_smul]
        exact D.add_mem (ha x) (hb x)
      | smul a b _ hb =>
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact hb _
  exact ⟨by rw [he]; exact hn, he⟩

end B0193
