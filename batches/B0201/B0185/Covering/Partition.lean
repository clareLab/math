module

public import B0185.Covering.Limit
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

open MeasureTheory
open scoped ENNReal

variable {A B X : Type} [Fintype A] [Fintype B] [MeasurableSpace X]

abbrev Bins (A B : Type) [Fintype A] [Fintype B] (τ : ℝ) :=
  A × B → Fin (levels (Fintype.card (A × B)) τ)

def bin (τ : ℝ) (Q : Table A B) : Bins A B τ :=
  fun z => quantize _ τ (Q z)

theorem measurable_bin (τ : ℝ) {q : X → Table A B} (hq : ∀ z, Measurable fun x => q x z) :
    Measurable (fun x => bin τ (q x)) := by
  apply Measurable.of_eval
  intro z
  let d := Fintype.card (A × B)
  let f : ℕ → Fin (levels d τ) :=
    fun n => ⟨min n ⌈(d : ℝ) / τ⌉₊, by unfold levels; omega⟩
  exact (measurable_of_countable f).comp ((hq z).mul_const ((d : ℝ) / τ)).nat_floor

theorem law_unit_interval {Q : Table A B} (hQ : IsLaw Q) (z : A × B) :
    Q z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hQ.1 z, (single_le_sum (fun j _ => hQ.1 j) (mem_univ z)).trans_eq hQ.2⟩

theorem productDistance_zero {Q : Table A B} (h : IsProductTable Q) :
    productDistance Q = 0 := by
  have he : prodWeight (law Q Prod.fst) (law Q Prod.snd) = Q :=
    funext fun z => (h.2 z.1 z.2).symm
  rw [productDistance, he]
  simp [tv]

theorem bin_distance {μ : Measure X} [IsFiniteMeasure μ] {q : X → Table A B}
    (hq : ∀ z, Measurable fun x => q x z) (hp : ∀ᵐ x ∂μ, IsProductTable (q x))
    {τ : ℝ} (ht : 0 < τ) {s : Set X} (hs : MeasurableSet s)
    (hc : ∀ x ∈ s, ∀ y ∈ s, bin τ (q x) = bin τ (q y))
    (hm : 0 < μ.real s) {Q : Table A B} (hQ : IsLaw Q)
    (he : ∀ z, μ.real s * Q z = ∫ x in s, q x z ∂μ) :
    productDistance Q ≤ 3 * (τ / 2) := by
  obtain ⟨y, hy, hpy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show μ s ≠ 0 from fun e => by simp [Measure.real, e] at hm) (ae_restrict_of_ae hp)
  let d := Fintype.card (A × B)
  have hd : 0 < d := by
    obtain ⟨z, -⟩ := exists_pos_of_isLaw hQ
    exact Fintype.card_pos_iff.mpr ⟨z⟩
  have hu : ∀ z, |Q z - q y z| ≤ τ / d := by
    intro z
    have hi : Integrable (fun x => q x z) μ := by
      refine Integrable.of_bound (hq z).aestronglyMeasurable 1 ?_
      filter_upwards [hp] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hx.1.1 z)]
      exact (law_unit_interval hx.1 z).2
    have hb : ∀ᵐ x ∂μ, x ∈ s → |q x z - q y z| ≤ τ / d := by
      filter_upwards [hp] with x hx
      intro hx'
      exact quantize_diameter hd ht (law_unit_interval hx.1 z) (law_unit_interval hpy.1 z)
        (congrFun (hc x hx' y hy) z)
    have hl := setIntegral_mono_on_ae (integrable_const (q y z - τ / d)).integrableOn
      hi.integrableOn hs (by
        filter_upwards [hb] with x hx
        intro hx'
        linarith [(abs_le.mp (hx hx')).1])
    have hr := setIntegral_mono_on_ae hi.integrableOn
      (integrable_const (q y z + τ / d)).integrableOn hs (by
        filter_upwards [hb] with x hx
        intro hx'
        linarith [(abs_le.mp (hx hx')).2])
    rw [setIntegral_const, smul_eq_mul, ← he z] at hl hr
    rw [abs_le]
    constructor <;> linarith [(mul_le_mul_iff_right₀ hm).mp hl, (mul_le_mul_iff_right₀ hm).mp hr]
  have hv : tv Q (q y) ≤ τ / 2 := by
    have hsum := sum_le_sum fun z (_ : z ∈ univ) => hu z
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    have h1 : (d : ℝ) * (τ / d) = τ := by field_simp
    unfold tv
    exact div_le_div_of_nonneg_right (hsum.trans_eq h1) two_pos.le
  have h := productDistance_le_add hQ hpy.1
  rw [productDistance_zero hpy] at h
  linarith

theorem partition_distance {μ : Measure X} [IsFiniteMeasure μ] {q : X → Table A B}
    (hq : ∀ z, Measurable fun x => q x z) (hp : ∀ᵐ x ∂μ, IsProductTable (q x))
    {τ : ℝ} (ht : 0 < τ) {L : Type} [Fintype L] {α : L → ℝ} (hα : IsLaw α)
    (s : L → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hc : ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, bin τ (q x) = bin τ (q y))
    (hm : ∀ i, α i = μ.real (s i)) {Q : L → Table A B} (hQ : ∀ i, IsLaw (Q i))
    (he : ∀ i z, α i * Q i z = ∫ x in s i, q x z ∂μ) :
    ∑ i, α i * productDistance (Q i) ≤ 3 * (τ / 2) := by
  have hu : ∀ i, α i * productDistance (Q i) ≤ α i * (3 * (τ / 2)) := by
    intro i
    rcases (hα.1 i).eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (bin_distance hq hp ht (hs i) (hc i)
      (by rw [← hm]; exact h) (hQ i) (fun z => by rw [← hm]; exact he i z)) h.le
  refine (sum_le_sum fun i _ => hu i).trans_eq ?_
  rw [← sum_mul, hα.2, one_mul]

end B0185
