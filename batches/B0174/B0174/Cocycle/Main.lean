module

public import B0174.Cocycle.Repair
public import B0174.Cocycle.Permutation
public import B0174.Integer.Threshold
public import B0034.Verify

public section

namespace B0174

open Finset Matrix B0034.Statements Classical

theorem exists_weighted_approximation (e : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ e ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
      (C : Matrix (Fin n) (Fin n) F), IsUnit C →
      graphHeight C ≤ (Real.log 2 / 2 + δ) * n →
      ∃ (s : Equiv.Perm (Fin n)) (w : Fin n → Fˣ),
        ((C - weightedPerm s w).rank : ℝ) ≤ e * n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min e (e * Real.log 2 / 3120), by positivity, min_le_left _ _, ?_⟩
  intro F _ _ n C hC hh
  obtain ⟨P, hp, hd⟩ := (B0034.R0078 F n C).2.2
  obtain ⟨s, w, rfl⟩ := exists_weightedPerm hp
  refine ⟨s, w, hd.trans ?_⟩
  rw [Matrix.rank_of_isUnit C hC, Fintype.card_fin, sub_self, mul_zero, add_zero]
  have h := mul_le_mul_of_nonneg_right (min_le_right e (e * Real.log 2 / 3120))
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  field_simp
  linarith

theorem near_monomial_repair (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ (F : Type) [Field F] (n : ℕ) (C : Fin r → Matrix (Fin n) (Fin n) F),
      (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ e * n) →
      (∀ i, ∃ M, IsMonomial M ∧ ((C i - M).rank : ℝ) ≤ e * n) →
      ∃ B : Fin r → Matrix (Fin n) (Fin n) F,
        (∀ i, IsUnit (B i) ∧ IsMonomial (B i)) ∧ (∀ i j, B i * B j = B j * B i) ∧
        ∀ i, ((C i - B i).rank : ℝ) ≤ ε * n := by
  obtain ⟨β, hβ, hc⟩ := exists_cocycle_repair r hr (ε / 3) (by positivity)
  let a := min (ε / 3) (β / (10 * r * r))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨d, hd, hp⟩ := exists_permutation_repair r hr a ha
  let e := min a d / 5
  have he : 0 < e := by unfold e; positivity
  have he1 : 5 * e ≤ a := by unfold e; linarith [min_le_left a d]
  have he2 : 5 * e ≤ d := by unfold e; linarith [min_le_right a d]
  refine ⟨e, he, ?_⟩
  intro F _ n C hcomm hm
  choose Q hQ hsw using hm
  choose s w hq using fun i => exists_weightedPerm (hQ i)
  simp only [hq] at hsw
  let M := fun i => weightedPerm (s i) (w i)
  have hM := rank_commutator_bound C M hcomm hsw
  have hs := weighted_permutation_bound s w (by positivity : 0 ≤ e + 4 * e) hM
  have hsd : (B0041.Statements.defectCount s : ℝ) ≤ 2 * r * r * d * n := by
    refine hs.trans ?_
    gcongr
    linarith
  obtain ⟨t, ht, hst⟩ := hp n s hsd
  let P := fun i => weightedPerm (t i) (w i)
  have hP : ∀ i, ((M i - P i).rank : ℝ) ≤ a * n := by
    intro i
    refine (Nat.cast_le.mpr (rank_weightedPerm_sub_le (s i) (t i) (w i) (w i))).trans ?_
    simpa only [ne_eq, Prod.mk.injEq, and_true] using hst i
  have hb := weighted_bad_bound t w (rank_commutator_bound M P hM hP)
  have hb' : ((badSet t w).card : ℝ) ≤ β * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have h1 : a * (10 * r * r) ≤ β :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    apply le_trans (b := 2 * (r : ℝ) * r * (5 * a))
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · linarith
  obtain ⟨u, v, hu, hv, huv⟩ := hc (Fin n) Fˣ t w ht hb'
  refine ⟨fun i => weightedPerm (u i) (v i),
    fun i => ⟨weightedPerm_unit _ _, weightedPerm_monomial _ _⟩, fun i j => ?_, fun i => ?_⟩
  · rw [weightedPerm_mul, weightedPerm_mul, hu i j, funext (hv j i)]
  · have hlast : ((P i - weightedPerm (u i) (v i)).rank : ℝ) ≤ ε / 3 * n := by
      apply (Nat.cast_le.mpr (rank_weightedPerm_sub_le (t i) (u i) (w i) (v i))).trans
      simpa only [Fintype.card_fin, ne_comm] using huv i
    have haε : a ≤ ε / 3 := min_le_left _ _
    have hsum : (e + a + ε / 3) * n ≤ ε * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hfirst : ((C i - M i).rank : ℝ) ≤ e * n := hsw i
    linarith [rank_distance_triangle (C i) (M i) (P i),
      rank_distance_triangle (C i) (P i) (weightedPerm (u i) (v i)), hP i]

theorem lowHeightRepair : Statements.LowHeightRepair := by
  intro r hr ε hε
  obtain ⟨e, he, hrep⟩ := near_monomial_repair r hr ε hε
  obtain ⟨δ, hδ, hδe, hm⟩ := exists_weighted_approximation e he
  refine ⟨δ, hδ, ?_⟩
  intro F _ _ n C hC hcomm hh
  refine hrep F n C (fun i j => (hcomm i j).trans
    (mul_le_mul_of_nonneg_right hδe (Nat.cast_nonneg _))) fun i => ?_
  obtain ⟨s, w, hw⟩ := hm F n (C i) (hC i) (hh i)
  exact ⟨_, weightedPerm_monomial s w, hw⟩

end B0174
