module

public import B0193.Algebra.PowerDifference
public import B0193.Algebra.PadicScalars
import Mathlib.Analysis.SpecificLimits.Normed

public section

namespace B0193

theorem uniform_difference {p d : ℕ} [hp : Fact p.Prime] {M : Type}
    [AddCommGroup M] [Module (PadicInt p) M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [CompactSpace M]
    (ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) M)
    (hc : Continuous (fun z : (Fin d → PadicInt p) × M => ρ (.ofAdd z.1) z.2))
    (v : Fin d → PadicInt p) (U : AddSubgroup M) (ho : IsOpen (U : Set M)) :
    ∃ n : ℕ, ∀ x : M, (ρ (.ofAdd v) ^ p ^ n) x - x ∈ U := by
  let f : PadicInt p × M → M := fun z => ρ (.ofAdd (z.1 • v)) z.2 - z.2
  have hf : Continuous f :=
    (hc.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)).sub continuous_snd
  have hs : ({0} : Set (PadicInt p)) ×ˢ (Set.univ : Set M) ⊆ f ⁻¹' (U : Set M) := by
    rintro ⟨r, x⟩ ⟨hr, _⟩
    obtain rfl : r = 0 := hr
    simp [f]
  obtain ⟨A, B, ha, _, hz, hb, h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (ho.preimage hf) hs
  have hlt : ‖(p : PadicInt p)‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).eventually
    (ha.mem_nhds (hz (Set.mem_singleton _))) |>.exists
  refine ⟨n, fun x => ?_⟩
  have ht := h (a := ((p : PadicInt p) ^ n, x)) ⟨hn, hb (Set.mem_univ _)⟩
  change ρ (.ofAdd (((p : PadicInt p) ^ n) • v)) x - x ∈ U at ht
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow] at ht
  exact ht

theorem uniform_padic_exponent {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module (PadicInt p) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] [ContinuousSMul (PadicInt p) M]
    (U : AddSubgroup M) (ho : IsOpen (U : Set M)) :
    ∃ e : ℕ, ∀ x : M, p ^ e • x ∈ U := by
  apply (padic_scalars p M).mp _ U ho
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro μ hμ
  let := μ
  let : ContinuousSMul (PadicInt p) M := hμ
  apply Module.ext'
  intro a x
  induction a using PadicInt.denseRange_intCast.induction_on
  · apply isClosed_eq <;> fun_prop
  · rename_i n
    simp only [Int.cast_smul_eq_zsmul]

end B0193
