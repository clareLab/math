module

public import B0172.Propeller.Optimality
public import B0172.Stability.Identification

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Finset Filter Topology Real
open scoped RealInnerProductSpace

theorem exists_three_cells_of_near_maximal (hP : PropellerEquality) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ (n k : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))), IsPartition A →
      9 / (8 * π) - δ ≤ ∑ l, ‖moment (A l)‖ ^ 2 →
        ∃ a b e : Fin k, a ≠ b ∧ b ≠ e ∧ a ≠ e ∧
          9 / (8 * π) - η ≤ ‖moment (A a)‖ ^ 2 + ‖moment (A b)‖ ^ 2 + ‖moment (A e)‖ ^ 2 ∧
          27 / (256 * π ^ 2) - η ≤
            ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2 := by
  by_contra h
  push Not at h
  choose n k A hA hF hbad using fun ν : ℕ ↦ h (1 / ((ν : ℝ) + 1)) (by positivity)
  set c : ℕ → ℕ → ℕ → ℝ := fun ν ↦ gramSchmidtCoordinate (rearrangedMoment (A ν))
  set δ : ℕ → ℝ := fun ν ↦ 9 / (8 * π) - ∑ l, ‖moment (A ν l)‖ ^ 2
  have hcoord : ∀ ν, IsApproximateCoordinates (c ν) (δ ν) :=
    fun ν ↦ isApproximateCoordinates hP (hA ν)
  obtain ⟨c₀, φ, hφ, hlim⟩ := exists_subseq_tendsto_coordinates (fun m ↦ (hcoord m).2.1)
  have hδ0 : ∀ ν, 0 ≤ δ ν := fun ν ↦ sub_nonneg.2 (hP _ _ _ (hA ν)).1
  have hδ1 : ∀ ν, δ ν ≤ 1 / ((ν : ℝ) + 1) := fun ν ↦ by
    have := hF ν
    simp only [δ]
    linarith
  have hδφ : Tendsto (fun m ↦ δ (φ m)) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ hδ0 _) (fun m ↦ hδ1 (φ m))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hlimc := isLimitCoordinates_of_tendsto (c := fun m ↦ c (φ m)) (δ := fun m ↦ δ (φ m))
    (fun m ↦ hcoord (φ m)) hδφ hlim
  obtain ⟨L, a, b, e, ha, hb, he, hab, hbe, hae, hna, hnb, hne, hinner⟩ :=
    exists_three_rows hP hlimc
  have hG : ∀ i l, i < L → Tendsto (fun m ↦
      ⟪rearrangedMoment (A (φ m)) i, rearrangedMoment (A (φ m)) l⟫) atTop
        (𝓝 ⟪coordinateVector c₀ L i, coordinateVector c₀ L l⟫) := by
    intro i l hi
    have : Tendsto (fun m ↦ ⟪coordinateVector (c (φ m)) L i, coordinateVector (c (φ m)) L l⟫)
        atTop (𝓝 ⟪coordinateVector c₀ L i, coordinateVector c₀ L l⟫) :=
      (tendsto_coordinateVector hlim L i).inner (tendsto_coordinateVector hlim L l)
    refine this.congr fun m ↦ ?_
    exact inner_coordinateVector_gramSchmidtCoordinate _ hi l
  have hN : ∀ i, i < L → ‖coordinateVector c₀ L i‖ ^ 2 = 3 / (8 * π) →
      Tendsto (fun m ↦ ‖rearrangedMoment (A (φ m)) i‖ ^ 2) atTop (𝓝 (3 / (8 * π))) := by
    intro i hi hni
    have := hG i i hi
    rw [real_inner_self_eq_norm_sq, hni] at this
    exact this.congr fun m ↦ real_inner_self_eq_norm_sq _
  have hNa := hN a ha hna
  have hNb := hN b hb hnb
  have hNe := hN e he hne
  have hGab := hG a b ha
  rw [hinner] at hGab
  have hpi := pi_pos
  have hS : Tendsto (fun m ↦ ‖rearrangedMoment (A (φ m)) a‖ ^ 2 +
      ‖rearrangedMoment (A (φ m)) b‖ ^ 2 + ‖rearrangedMoment (A (φ m)) e‖ ^ 2) atTop
        (𝓝 (9 / (8 * π))) := by
    have := (hNa.add hNb).add hNe
    convert this using 2
    ring
  have hD : Tendsto (fun m ↦ ‖rearrangedMoment (A (φ m)) a‖ ^ 2 *
      ‖rearrangedMoment (A (φ m)) b‖ ^ 2 -
        ⟪rearrangedMoment (A (φ m)) a, rearrangedMoment (A (φ m)) b⟫ ^ 2) atTop
          (𝓝 (27 / (256 * π ^ 2))) := by
    have := (hNa.mul hNb).sub (hGab.pow 2)
    convert this using 2
    ring
  have hpos : (0 : ℝ) < 3 / (8 * π) := by positivity
  have ev1 := hS.eventually (lt_mem_nhds (show 9 / (8 * π) - η < 9 / (8 * π) by linarith))
  have ev2 := hD.eventually
    (lt_mem_nhds (show 27 / (256 * π ^ 2) - η < 27 / (256 * π ^ 2) by linarith))
  have ev3 := hNa.eventually (lt_mem_nhds hpos)
  have ev4 := hNb.eventually (lt_mem_nhds hpos)
  have ev5 := hNe.eventually (lt_mem_nhds hpos)
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := (ev1.and (ev2.and (ev3.and (ev4.and ev5)))).exists
  set ν := φ m
  have hlt : ∀ i, 0 < ‖rearrangedMoment (A ν) i‖ ^ 2 → i < k ν := by
    intro i hi
    by_contra h'
    rw [rearrangedMoment_of_le (A ν) (not_lt.1 h'), norm_zero] at hi
    simp at hi
  have hak := hlt a h3
  have hbk := hlt b h4
  have hek := hlt e h5
  have hm : ∀ i (hi : i < k ν),
      moment (A ν (massOrder (A ν) ⟨i, hi⟩)) = rearrangedMoment (A ν) i := by
    intro i hi
    simp [rearrangedMoment, hi]
  have hinj : ∀ i j (hi : i < k ν) (hj : j < k ν), i ≠ j →
      massOrder (A ν) ⟨i, hi⟩ ≠ massOrder (A ν) ⟨j, hj⟩ := by
    intro i j hi hj hij h'
    exact hij (congrArg Fin.val ((massOrder (A ν)).injective h'))
  have hcon := hbad ν (massOrder (A ν) ⟨a, hak⟩) (massOrder (A ν) ⟨b, hbk⟩)
    (massOrder (A ν) ⟨e, hek⟩) (hinj a b hak hbk hab) (hinj b e hbk hek hbe)
    (hinj a e hak hek hae)
  rw [hm a hak, hm b hbk, hm e hek] at hcon
  have := hcon h1.le
  linarith

end B0172
