module

public import B0068.Cone.NormalCone
public import B0068.Median.FirstOrder
public import B0068.Median.BlockValue

@[expose] public section

namespace B0068

open MeasureTheory ProbabilityTheory Real Set B0049 EuclideanGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [DecidableEq E]

theorem cases_of_medianValue_eq {k : ℕ} {w : Fin k → ℝ} {x : Fin k → E} (hw : ∀ i, 0 ≤ w i)
    (hV : 0 < bestBlockValue w) (hμ : 0 < firstIntrinsicVolume x)
    (hM : medianValue w x = bestBlockValue w * firstIntrinsicVolume x) :
    (∀ i, x i ∈ convexHull ℝ (x '' {i | 0 < w i})) ∧
      ((∃ y₁ y₂, y₁ ≠ y₂ ∧ x '' {i | 0 < w i} = {y₁, y₂} ∧
          min (∑ i with x i = y₁, w i) (∑ i with x i = y₂, w i) = bestBlockValue w) ∨
        ∃ y : Fin 3 → E, AffineIndependent ℝ y ∧ x '' {i | 0 < w i} = range y ∧
          ∀ j, ∑ i with x i = y j, w i =
            bestBlockValue w * cos (∠ (y (j + 1)) (y j) (y (j + 2)) / 2)) := by
  have : NeZero k := neZero_of_firstIntrinsicVolume_pos hμ
  have hle_half : ∀ i, gaussianMass (normalCone x (x i)) ≤ 1 / 2 := fun i ↦ by
    obtain ⟨l, hl⟩ := exists_ne_of_firstIntrinsicVolume_pos hμ (x i)
    exact gaussianMass_normalCone_le_half hl
  have hsin_le := mul_sin_le_weight hw hM
  obtain ⟨V, hVdef⟩ : ∃ V, bestBlockValue w = V := ⟨_, rfl⟩
  rw [hVdef] at hV hM hsin_le ⊢
  set P := (Finset.univ.image x).filter fun y ↦ 0 < gaussianMass (normalCone x y) with hPdef
  have hP : ∀ y, y ∈ P ↔ y ∈ range x ∧ 0 < gaussianMass (normalCone x y) := by
    intro y
    simp [hPdef, mem_range]
  have hsum_one : ∑ y ∈ P, gaussianMass (normalCone x y) = 1 := by
    have h0 : ∀ y ∈ Finset.univ.image x, gaussianMass (normalCone x y) ≠ 0 →
        0 < gaussianMass (normalCone x y) := fun y _ h ↦
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
    rw [hPdef, Finset.sum_filter_of_ne h0]
    exact sum_gaussianMass_normalCone x
  have hle_half' : ∀ y ∈ P, gaussianMass (normalCone x y) ≤ 1 / 2 := by
    intro y hy
    obtain ⟨⟨i, rfl⟩, -⟩ := (hP y).1 hy
    exact hle_half i
  have hweight_pos : ∀ y ∈ P, ∃ i, x i = y ∧ 0 < w i := by
    intro y hy
    obtain ⟨⟨i₀, rfl⟩, hp⟩ := (hP _).1 hy
    have hs : 0 < sin (π * gaussianMass (normalCone x (x i₀))) :=
      sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp) (by nlinarith [hle_half i₀, pi_pos])
    by_contra hcon
    push Not at hcon
    have h0 : ∑ i with x i = x i₀, w i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hcon i (Finset.mem_filter.1 hi).2
    nlinarith [hsin_le i₀]
  have hsub_support :
      {y | y ∈ range x ∧ 0 < gaussianMass (normalCone x y)} ⊆ x '' {i | 0 < w i} := by
    intro y hy
    obtain ⟨i, hi, hwi⟩ := hweight_pos y ((hP y).2 hy)
    exact ⟨i, hwi, hi⟩
  have hhull : ∀ i, x i ∈ convexHull ℝ (x '' {i | 0 < w i}) := fun i ↦
    convexHull_mono hsub_support (mem_convexHull_of_gaussianMass_pos i)
  refine ⟨hhull, ?_⟩
  have hcard2 : 2 ≤ P.card := by
    by_contra hc
    have h1 : (P.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : P.card ≤ 1)
    have h2 := Finset.sum_le_card_nsmul P (fun y ↦ gaussianMass (normalCone x y)) (1 / 2)
      hle_half'
    rw [nsmul_eq_mul, hsum_one] at h2
    nlinarith
  rcases (show P.card = 2 ∨ 3 ≤ P.card by omega) with h2 | h3
  · left
    obtain ⟨y₁, y₂, hne, hP2⟩ := Finset.card_eq_two.1 h2
    have hy₁ : y₁ ∈ P := by rw [hP2]; simp
    have hy₂ : y₂ ∈ P := by rw [hP2]; simp
    have hsum2 : gaussianMass (normalCone x y₁) + gaussianMass (normalCone x y₂) = 1 := by
      have h := hsum_one
      rw [hP2, Finset.sum_pair hne] at h
      exact h
    obtain ⟨⟨i₁, hi₁⟩, -⟩ := (hP y₁).1 hy₁
    obtain ⟨⟨i₂, hi₂⟩, -⟩ := (hP y₂).1 hy₂
    have hp1 := hle_half i₁
    have hp2 := hle_half i₂
    rw [hi₁] at hp1
    rw [hi₂] at hp2
    have hω : ∀ i, x i = y₁ ∨ x i = y₂ → V ≤ ∑ l with x l = x i, w l := by
      intro i hi
      have h := hsin_le i
      have hhalf : gaussianMass (normalCone x (x i)) = 1 / 2 := by
        rcases hi with hi | hi <;> rw [hi] <;> linarith
      rw [hhalf, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, mul_one] at h
      exact h
    have hω₁ : V ≤ ∑ i with x i = y₁, w i := by
      have := hω i₁ (Or.inl hi₁)
      rwa [hi₁] at this
    have hω₂ : V ≤ ∑ i with x i = y₂, w i := by
      have := hω i₂ (Or.inr hi₂)
      rwa [hi₂] at this
    have hc : ∀ i, 0 < w i → x i = y₁ ∨ x i = y₂ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i₀, hw₀, h₁, h₂⟩ := hcon
      set c := ∑ i with x i ≠ y₁ ∧ x i ≠ y₂, w i with hcdef
      have hcpos : 0 < c := lt_of_lt_of_le hw₀ (Finset.single_le_sum (fun i _ ↦ hw i)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂⟩))
      set β : Fin k → Fin 3 := fun i ↦ if x i = y₁ then 0 else if x i = y₂ then 2 else 1
        with hβ
      have hb0 : blockSum w β 0 = ∑ i with x i = y₁, w i := blockSum_eq_sum_filter w fun i ↦ by
        simp only [hβ]
        by_cases e1 : x i = y₁
        · simp [e1]
        · by_cases e2 : x i = y₂ <;> simp [e1, e2]
      have hb1 : blockSum w β 1 = c := by
        rw [hcdef]
        refine blockSum_eq_sum_filter w fun i ↦ ?_
        simp only [hβ]
        by_cases e1 : x i = y₁
        · simp [e1]
        · by_cases e2 : x i = y₂ <;> simp [e1, e2, Ne.symm hne]
      have hb2 : blockSum w β 2 = ∑ i with x i = y₂, w i := blockSum_eq_sum_filter w fun i ↦ by
        simp only [hβ]
        by_cases e1 : x i = y₁
        · simp [e1, hne]
        · by_cases e2 : x i = y₂ <;> simp [e1, e2, Ne.symm hne]
      set t := min (c / V) 1 / 4 with htdef
      have ht0 : 0 < t := by
        rw [htdef]
        exact div_pos (lt_min (div_pos hcpos hV) one_pos) (by norm_num)
      have ht1 : t ≤ 1 / 4 := by
        rw [htdef]
        linarith [min_le_right (c / V) 1]
      have htc : V * t ≤ c / 4 := by
        have h := min_le_left (c / V) 1
        rw [htdef]
        have e : V * (c / V) = c := mul_div_cancel₀ c hV.ne'
        nlinarith
      set q : Fin 3 → ℝ := ![1 / 2 - t / 2, t, 1 / 2 - t / 2] with hq
      have q0 : q 0 = 1 / 2 - t / 2 := rfl
      have q1 : q 1 = t := rfl
      have q2 : q 2 = 1 / 2 - t / 2 := rfl
      have hs : ∀ z : ℝ, V * sin z ≤ V := fun z ↦ by nlinarith [sin_le_one z]
      have hct : V * sin (π * t) < c := by
        have h1 := mul_lt_mul_of_pos_left (sin_lt (mul_pos pi_pos ht0)) hV
        have h2 := mul_le_mul_of_nonneg_left htc pi_pos.le
        have h3 := mul_le_mul_of_nonneg_right pi_le_four hcpos.le
        nlinarith
      obtain ⟨τ, hτ⟩ := exists_lt_bestBlockValue_of_lt_weight Finset.univ q (blockSum w β) hV
        (by
          intro l _
          rcases fin_three_cases l with rfl | rfl | rfl
          · rw [q0]
            constructor <;> linarith
          · rw [q1]
            constructor <;> linarith
          · rw [q2]
            constructor <;> linarith)
        (by
          rw [Fin.sum_univ_three, q0, q1, q2]
          ring)
        (by
          intro l _
          rcases fin_three_cases l with rfl | rfl | rfl
          · rw [hb0]
            exact (hs _).trans hω₁
          · rw [hb1, q1]
            exact hct.le
          · rw [hb2]
            exact (hs _).trans hω₂)
        (Finset.mem_univ 1)
        (by
          rw [hb1, q1]
          exact hct)
      have h := bestBlockValue_fiber_le Finset.univ w β (fun i ↦ Finset.mem_univ _) τ
      exact lt_irrefl V (hτ.trans_le (h.trans_eq hVdef))
    refine ⟨y₁, y₂, hne, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases hc i hi with h | h
        · rw [h]
          exact mem_insert _ _
        · rw [h]
          exact mem_insert_of_mem _ (mem_singleton _)
      · rintro (rfl | rfl)
        · obtain ⟨i, hi, hwi⟩ := hweight_pos _ hy₁
          exact ⟨i, hwi, hi⟩
        · obtain ⟨i, hi, hwi⟩ := hweight_pos _ hy₂
          exact ⟨i, hwi, hi⟩
    · refine le_antisymm ?_ (le_min hω₁ hω₂)
      set β : Fin k → Fin 3 := fun i ↦ if x i = y₁ then 0 else 1 with hβ
      have hb0 : blockSum w β 0 = ∑ i with x i = y₁, w i := blockSum_eq_sum_filter w fun i ↦ by
        simp only [hβ]
        by_cases e1 : x i = y₁ <;> simp [e1]
      have hb1 : ∑ i with x i = y₂, w i ≤ blockSum w β 1 := le_blockSum_of_imp hw fun i hi ↦ by
        simp only [hβ, hi, Ne.symm hne, ite_false]
      have hb2 : blockSum w β 2 = 0 := by
        unfold blockSum
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hβ] at hi
        split_ifs at hi <;> simp at hi
      have hnn : ∀ j, 0 ≤ blockSum w β j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hw i
      have hv := blockValue_of_two w β (hnn 0) (hnn 1) hb2
      have hle := blockValue_le_best w β
      rw [hv, hb0, hVdef] at hle
      exact (min_le_min le_rfl hb1).trans hle
  · right
    have hlt : ∀ y ∈ P, gaussianMass (normalCone x y) < 1 / 2 := by
      intro y hy
      have h2' : 1 < (P.erase y).card := by
        rw [Finset.card_erase_of_mem hy]
        omega
      obtain ⟨y₁, y₂, hy₁, hy₂, h12⟩ := Finset.one_lt_card_iff.1 h2'
      rw [Finset.mem_erase] at hy₁ hy₂
      have m₁ := (hP _).1 hy₁.2
      have m₂ := (hP _).1 hy₂.2
      have m := (hP _).1 hy
      exact gaussianMass_normalCone_lt_half m₁.1 m₂.1
        (not_collinear_of_gaussianMass_pos m₁.1 m.1 m₂.1 hy₁.1 h12 (Ne.symm hy₂.1) m₁.2 m.2 m₂.2)
    obtain ⟨y₀, hy₀⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
    set r : E → E := fun z ↦ if z ∈ P then z else y₀ with hr
    have hrP : ∀ i, r (x i) ∈ P := fun i ↦ by
      simp only [hr]
      split_ifs with h
      · exact h
      · exact hy₀
    set a : E → ℝ := fun y ↦ ∑ i with r (x i) = y, w i with ha
    have hωa : ∀ y ∈ P, ∑ i with x i = y, w i ≤ a y := by
      intro y hy
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hw i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simp only [hr, hi, hy, ite_true]
    have hsin : ∀ y ∈ P, V * sin (π * gaussianMass (normalCone x y)) ≤ ∑ i with x i = y, w i := by
      intro y hy
      obtain ⟨⟨i, rfl⟩, -⟩ := (hP _).1 hy
      exact hsin_le i
    have hq : ∀ y ∈ P, 0 < gaussianMass (normalCone x y) ∧ gaussianMass (normalCone x y) < 1 / 2 :=
      fun y hy ↦ ⟨((hP y).1 hy).2, hlt y hy⟩
    have hcontra : ∀ τ : E → Fin 3, ¬V < bestBlockValue fun j ↦ ∑ y ∈ P with τ y = j, a y :=
      fun τ hτ ↦ lt_irrefl V (hτ.trans_le
        ((bestBlockValue_fiber_le P w (fun i ↦ r (x i)) hrP τ).trans_eq hVdef))
    have h3' : P.card = 3 := by
      by_contra hne
      obtain ⟨τ, hτ⟩ := exists_lt_bestBlockValue_of_four_le_card P
        (fun y ↦ gaussianMass (normalCone x y)) a hV (by omega) hq hsum_one
        fun y hy ↦ (hsin y hy).trans (hωa y hy)
      exact hcontra τ hτ
    have heq : ∀ y ∈ P, a y = V * sin (π * gaussianMass (normalCone x y)) := by
      intro y hy
      refine le_antisymm ?_ ((hsin y hy).trans (hωa y hy))
      by_contra hne
      push Not at hne
      obtain ⟨τ, hτ⟩ := exists_lt_bestBlockValue_of_lt_weight P
        (fun y ↦ gaussianMass (normalCone x y)) a hV (fun y hy ↦ ⟨(hq y hy).1.le, (hq y hy).2⟩)
        hsum_one (fun y hy ↦ (hsin y hy).trans (hωa y hy)) hy hne
      exact hcontra τ hτ
    have hωeq : ∀ y ∈ P, ∑ i with x i = y, w i = V * sin (π * gaussianMass (normalCone x y)) :=
      fun y hy ↦ le_antisymm ((hωa y hy).trans (heq y hy).le) (hsin y hy)
    have hY : ∀ i, 0 < w i → x i ∈ P := by
      intro i hwi
      by_contra hni
      have hsub : insert i (Finset.univ.filter fun l ↦ x l = y₀) ⊆
          Finset.univ.filter fun l ↦ r (x l) = y₀ := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rcases hl with rfl | hl
        · simp only [hr, hni, ite_false]
        · simp only [hr, hl, hy₀, ite_true]
      have hnot : i ∉ Finset.univ.filter fun l ↦ x l = y₀ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        exact hni (h ▸ hy₀)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hw l
      rw [Finset.sum_insert hnot] at h1
      have h2 := heq y₀ hy₀
      have h3 := hωeq y₀ hy₀
      simp only [ha] at h2
      linarith
    have hYeq : x '' {i | 0 < w i} = ↑P := by
      ext z
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hY i hi
      · intro hz
        obtain ⟨i, hi, hwi⟩ := hweight_pos z hz
        exact ⟨i, hwi, hi⟩
    obtain ⟨z₀, z₁, z₂, h01, h02, h12, hV3⟩ := Finset.card_eq_three.1 h3'
    have hz : ∀ z ∈ ({z₀, z₁, z₂} : Finset E),
        z ∈ range x ∧ 0 < gaussianMass (normalCone x z) := fun z hz ↦
      (hP z).1 (by rw [hV3]; exact hz)
    have m₀ := hz z₀ (by simp)
    have m₁ := hz z₁ (by simp)
    have m₂ := hz z₂ (by simp)
    have hind : AffineIndependent ℝ ![z₀, z₁, z₂] :=
      affineIndependent_iff_not_collinear_set.2
        (not_collinear_of_gaussianMass_pos m₀.1 m₁.1 m₂.1 h01 h02 h12 m₀.2 m₁.2 m₂.2)
    have hrange : range ![z₀, z₁, z₂] = ↑P := by
      rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union, hV3]
      simp
    refine ⟨![z₀, z₁, z₂], hind, hYeq.trans hrange.symm, fun j ↦ ?_⟩
    have hyj : ![z₀, z₁, z₂] j ∈ P := by
      rw [← Finset.mem_coe, ← hrange]
      exact mem_range_self j
    have hx : ∀ i, x i ∈ convexHull ℝ (range ![z₀, z₁, z₂]) := by
      intro i
      rw [hrange, ← hYeq]
      exact hhull i
    have hmass := gaussianMass_normalCone_triangle (fun l ↦ ((hP _).1 (by
      rw [← Finset.mem_coe, ← hrange]
      exact mem_range_self l)).1) hind hx j
    rw [hωeq _ hyj, hmass]
    congr 1
    rw [show π * ((π - ∠ (![z₀, z₁, z₂] (j + 1)) (![z₀, z₁, z₂] j) (![z₀, z₁, z₂] (j + 2))) /
        (2 * π)) = π / 2 - ∠ (![z₀, z₁, z₂] (j + 1)) (![z₀, z₁, z₂] j) (![z₀, z₁, z₂] (j + 2)) / 2
      by field_simp, sin_pi_div_two_sub]

end B0068
