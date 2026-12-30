module

public import B0193.Statements.Main
import Mathlib.FieldTheory.Galois.Infinite

public section

namespace B0193

theorem axis_injective (p : ℕ) [hp : Fact p.Prime] (D : Type) [CommGroup D] (n : ℕ) :
    Function.Injective (axisHom p D n) := by
  intro x y he
  have hn : (p : PadicInt p) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have h : (p : PadicInt p) ^ n * x.toAdd = (p : PadicInt p) ^ n * y.toAdd :=
    congrArg (fun z : Multiplicative (PadicInt p) × D => z.1.toAdd) he
  have e : x.toAdd = y.toAdd := mul_left_cancel₀ hn h
  exact congrArg (@Multiplicative.ofAdd (PadicInt p)) e

theorem axis_open (p : ℕ) [hp : Fact p.Prime] (D : Type) [CommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] (n : ℕ) :
    IsOpen ((axisHom p D n).range : Set (Multiplicative (PadicInt p) × D)) := by
  let B := Metric.closedBall (0 : PadicInt p) ((p : ℝ) ^ (-n : ℤ))
  have ho : IsOpen B := IsUltrametricDist.isOpen_closedBall _
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have he : ((axisHom p D n).range : Set (Multiplicative (PadicInt p) × D)) =
      (fun z => z.1.toAdd) ⁻¹' B ∩ Prod.snd ⁻¹' {1} := by
    ext z
    change (∃ x, axisHom p D n x = z) ↔ z.1.toAdd ∈ B ∧ z.2 = 1
    rw [show z.1.toAdd ∈ B ↔ (p : PadicInt p) ^ n ∣ z.1.toAdd by
      unfold B
      rw [Metric.mem_closedBall, dist_zero_right,
        PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.toAdd, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, hz⟩
      exact ⟨.ofAdd x, Prod.ext (congrArg Multiplicative.ofAdd hx.symm) hz.symm⟩
  rw [he]
  exact (ho.preimage continuous_fst).inter ((isOpen_discrete _).preimage continuous_snd)

theorem axis_fixed_field : Statements.AxisFixedField := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq n H E
  have ho : IsOpen (H : Set (Ω ≃ₐ[K] Ω)) := (axis_open p D n).preimage cq
  let U : OpenSubgroup (Ω ≃ₐ[K] Ω) := ⟨H, ho⟩
  let V : ClosedSubgroup (Ω ≃ₐ[K] Ω) := ⟨H, U.isClosed⟩
  have he : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField V
  refine ⟨he, (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp ?_⟩
  rw [he]
  exact ⟨ho, inferInstanceAs ((axisHom p D n).range.comap q).Normal⟩

end B0193
