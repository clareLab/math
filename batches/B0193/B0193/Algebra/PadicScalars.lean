module

public import B0193.Algebra.DenseScalarExtension
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecificLimits.Normed

public section

namespace B0193

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem continuous_reduction (n : ℕ) {Z : Type} [TopologicalSpace Z]
    (f : ZMod (p ^ n) → Z) :
    Continuous fun x : PadicInt p => f (PadicInt.toZModPow n x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x
    (show (0 : ℝ) < (p : ℝ) ^ (-n : ℤ) from zpow_pos hp _)] with y hy
  apply congrArg f
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

theorem padic_scalars : Statements.PadicScalars := by
  intro p hp M _ _ _ _ _ _
  constructor
  · rintro ⟨μ, hc, _⟩ U ho
    let := μ
    let : ContinuousSMul (PadicInt p) M := hc
    have hs : ({0} : Set (PadicInt p)) ×ˢ (Set.univ : Set M) ⊆
        (fun z : PadicInt p × M => z.1 • z.2) ⁻¹' (U : Set M) := by
      rintro ⟨r, x⟩ ⟨hr, _⟩
      obtain rfl : r = 0 := hr
      simp
    obtain ⟨A, B, ha, _, hz, hb, h⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (ho.preimage continuous_smul) hs
    have hlt : ‖(p : PadicInt p)‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).eventually
      (ha.mem_nhds (hz (Set.mem_singleton _))) |>.exists
    refine ⟨n, fun x => ?_⟩
    rw [← Nat.cast_smul_eq_nsmul (PadicInt p), Nat.cast_pow]
    exact h (a := ((p : PadicInt p) ^ n, x)) ⟨hn, hb (Set.mem_univ _)⟩
  · intro h
    have he : DenseRange (Int.castRingHom (PadicInt p)) := PadicInt.denseRange_intCast
    have hex := dense_scalar_extension ℤ (PadicInt p) M _ he
    have hg : ∀ U : AddSubgroup M, IsOpen (U : Set M) →
        ∃ f : PadicInt p × M → M ⧸ U, Continuous f ∧
          ∀ (a : ℤ) x, f (a, x) = QuotientAddGroup.mk (a • x) := by
      intro U ho
      obtain ⟨n, hn⟩ := h U ho
      let := QuotientAddGroup.zmodModule (H := U) hn
      let : DiscreteTopology (M ⧸ U) := QuotientAddGroup.discreteTopology ho
      let : TopologicalSpace (ZMod (p ^ n)) := ⊥
      let : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
      refine ⟨fun z => PadicInt.toZModPow n z.1 • (QuotientAddGroup.mk z.2 : M ⧸ U), ?_, ?_⟩
      · have hc : Continuous fun t : ZMod (p ^ n) × (M ⧸ U) => t.1 • t.2 :=
          continuous_of_discreteTopology
        exact hc.comp (((continuous_reduction n id).comp continuous_fst).prodMk
          (QuotientAddGroup.continuous_mk.comp continuous_snd))
      · intro a x
        dsimp only
        rw [map_intCast, Int.cast_smul_eq_zsmul, QuotientAddGroup.mk_zsmul]
    obtain ⟨μ, hμ, hu⟩ := hex hg
    refine ⟨μ, hμ.1, fun ν hν => hu ν ⟨hν, ?_⟩⟩
    let := ν
    intro a x
    exact Int.cast_smul_eq_zsmul (PadicInt p) a x

end B0193
