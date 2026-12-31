module

public import B0135.Entropy.Measure
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0135

open MeasureTheory Finset

variable {Γ A : Type*}

def restrictPattern (W : Finset Γ) (x : Γ → A) : W → A := fun w => x w

theorem mem_cylinder_iff (W : Finset Γ) (a : W → A) (x : Γ → A) :
    x ∈ cylinder W a ↔ restrictPattern W x = a := by
  constructor
  · intro hx
    funext w
    exact hx w
  · intro hx w
    rw [← hx]
    rfl

theorem ncard_setOf_eq_card_filter {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P] :
    {v | P v}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

theorem ncard_restrictPattern_mem [Group Γ] {V : Type*} [Finite V] [MulAction Γ V]
    (φ : V → A) (W : Finset Γ) (S : Finset (W → A)) :
    {v | restrictPattern W (nameOn φ v) ∈ S}.ncard =
      ∑ a ∈ S, {v | nameOn φ v ∈ cylinder W a}.ncard := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [ncard_setOf_eq_card_filter, Finset.card_eq_sum_card_fiberwise
    (s := univ.filter fun v => restrictPattern W (nameOn φ v) ∈ S)
    (f := fun v => restrictPattern W (nameOn φ v)) (t := S) (fun v hv => by simpa using hv)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ncard_setOf_eq_card_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cylinder_iff]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨h ▸ ha, h⟩

theorem preimage_restrictPattern_eq (W : Finset Γ) (S : Finset (W → A)) :
    restrictPattern W ⁻¹' (S : Set (W → A)) = ⋃ a ∈ S, cylinder W a := by
  ext x
  simp [mem_cylinder_iff]

theorem measure_preimage_restrictPattern [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (Γ → A)) (W : Finset Γ) (S : Finset (W → A)) :
    μ (restrictPattern W ⁻¹' (S : Set (W → A))) = ∑ a ∈ S, μ (cylinder W a) := by
  rw [preimage_restrictPattern_eq]
  refine measure_biUnion_finset (fun a _ a' _ hne => ?_) fun a _ => ?_
  swap
  · have : cylinder W a = ⋂ w : W, (fun x : Γ → A => x w) ⁻¹' {a w} := by
      ext x
      simp [cylinder]
    rw [this]
    exact MeasurableSet.iInter fun w => measurable_pi_apply _ (measurableSet_singleton _)
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  rw [mem_cylinder_iff] at hx hx'
  rw [← hx, ← hx']

theorem abs_frequency_sub_measure_le [Group Γ] {V : Type*} [Finite V] [MulAction Γ V]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure (Γ → A)) [IsFiniteMeasure μ]
    (W : Finset Γ) (ε : ℝ) {φ : V → A} (hφ : φ ∈ measureMicrostatesOn V μ W ε)
    (S : Finset (W → A)) :
    |({v | restrictPattern W (nameOn φ v) ∈ S}.ncard : ℝ) / Nat.card V -
      (μ (restrictPattern W ⁻¹' (S : Set (W → A)))).toReal| ≤ S.card * ε := by
  rw [ncard_restrictPattern_mem, measure_preimage_restrictPattern,
    ENNReal.toReal_sum fun a _ => measure_ne_top μ _]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ S, |({v | nameOn φ v ∈ cylinder W a}.ncard : ℝ) / Nat.card V -
        (μ (cylinder W a)).toReal|
      ≤ ∑ _a ∈ S, ε := Finset.sum_le_sum fun a _ => (hφ a).le
    _ = S.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]

end B0135
