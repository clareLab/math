module

public import B0172.Stability.LossBounds
public import B0172.Stability.MomentStability
public import B0172.Stability.SliceBounds

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace symmDiff

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem isPartition_ite {A P : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hP : IsPartition P) {G : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G) :
    IsPartition fun m ↦ G.ite (A m) (P m) := by
  refine ⟨fun m ↦ hG.ite (hA.1 m) (hP.1 m), ?_⟩
  filter_upwards [hA.2, hP.2] with x hxA hxP
  obtain ⟨a, ha, hau⟩ := hxA
  obtain ⟨b, hb, hbu⟩ := hxP
  by_cases hx : x ∈ G
  · refine ⟨a, ?_, fun m hm ↦ ?_⟩
    · change x ∈ A a ∩ G ∪ P a \ G
      exact Or.inl ⟨ha, hx⟩
    · change x ∈ A m ∩ G ∪ P m \ G at hm
      rcases hm with hm | hm
      · exact hau m hm.1
      · exact absurd hx hm.2
  · refine ⟨b, ?_, fun m hm ↦ ?_⟩
    · change x ∈ A b ∩ G ∪ P b \ G
      exact Or.inr ⟨hb, hx⟩
    · change x ∈ A m ∩ G ∪ P m \ G at hm
      rcases hm with hm | hm
      · exact absurd hm.2 hx
      · exact hbu m hm.1

theorem moment_inter_add_sdiff {S : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : MeasurableSet T) :
    moment (S ∩ T) + moment (S \ T) = moment S :=
  integral_inter_add_sdiff hT integrable_id_stdGaussian.integrableOn

theorem moment_ite {A P G : Set (EuclideanSpace ℝ (Fin n))} (hP : MeasurableSet P)
    (hG : MeasurableSet G) : moment (G.ite A P) = moment (A ∩ G) + moment (P \ G) :=
  setIntegral_union (Set.disjoint_left.2 fun _ hx hx' ↦ hx'.2 hx.2) (hP.diff hG)
    integrable_id_stdGaussian.integrableOn integrable_id_stdGaussian.integrableOn

theorem moment_sub_moment_ite {A P G : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hP : MeasurableSet P) (hG : MeasurableSet G) :
    moment A - moment (G.ite A P) = moment ((A \ P) \ G) - moment ((P \ A) \ G) := by
  have h1 := moment_inter_add_sdiff (S := A) hG
  have h2 := moment_ite (A := A) hP hG
  have h3 := moment_inter_add_sdiff (S := A \ G) hP
  have h4 := moment_inter_add_sdiff (S := P \ G) hA
  have e1 : (A \ G) ∩ P = (P \ G) ∩ A := by
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have e2 : (A \ G) \ P = (A \ P) \ G := by
    ext x
    simp only [Set.mem_sdiff]
    tauto
  have e3 : (P \ G) \ A = (P \ A) \ G := by
    ext x
    simp only [Set.mem_sdiff]
    tauto
  rw [e1, e2] at h3
  rw [e3] at h4
  rw [h2, ← h1, ← h3, ← h4]
  abel

theorem indicator_ite_of_mem {G s s' : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ G) :
    (G.ite s s').indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x = s.indicator 1 x := by
  by_cases h : x ∈ s
  · have hm : x ∈ G.ite s s' := by
      change x ∈ s ∩ G ∪ s' \ G
      exact Or.inl ⟨h, hx⟩
    rw [indicator_of_mem h, indicator_of_mem hm]
  · have hm : x ∉ G.ite s s' := by
      change x ∉ s ∩ G ∪ s' \ G
      rintro (h' | h')
      · exact h h'.1
      · exact h'.2 hx
    rw [indicator_of_notMem h, indicator_of_notMem hm]

theorem indicator_ite_of_notMem {G s s' : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ G) :
    (G.ite s s').indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x = s'.indicator 1 x := by
  by_cases h : x ∈ s'
  · have hm : x ∈ G.ite s s' := by
      change x ∈ s ∩ G ∪ s' \ G
      exact Or.inr ⟨h, hx⟩
    rw [indicator_of_mem h, indicator_of_mem hm]
  · have hm : x ∉ G.ite s s' := by
      change x ∉ s ∩ G ∪ s' \ G
      rintro (h' | h')
      · exact hx h'.2
      · exact h h'.1
    rw [indicator_of_notMem h, indicator_of_notMem hm]

theorem propellerLoss_ite (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (G : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    propellerLoss ρ u v σ (fun m ↦ G.ite (A m) (propeller u v σ m)) x =
      G.indicator (propellerLoss ρ u v σ A) x := by
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx]
    unfold propellerLoss
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [indicator_ite_of_mem hx]
  · rw [indicator_of_notMem hx]
    unfold propellerLoss
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [indicator_ite_of_notMem hx, sub_self, zero_mul]

theorem noiseStabilitySlope_propeller_sub {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ m, MeasurableSet (A m)) (σ : Fin 3 ↪ Fin k) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A =
      2 * ∫ x, propellerLoss ρ u v σ A x ∂γ -
        ∑ m, ‖moment (A m) - moment (propeller u v σ m)‖ ^ 2 -
          noiseStabilityRemainder ρ A (propeller u v σ) := by
  have h := noiseStabilitySlope_sub hA (propeller_partition_value hu hv huv σ).1.1 hρ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [integral_propellerLoss hu hv huv hA σ hρ]
  linarith

theorem measure_ite_eq_zero {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k) {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : G ⊆ ⋃ j, A (σ j)) {m : Fin k} (hm : ∀ j, σ j ≠ m) :
    γ (G.ite (A m) (propeller u v σ m)) = 0 := by
  rw [propeller_apply_of_notMem u v σ hm]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hA.2] with x hxA hx
  obtain ⟨a, -, hau⟩ := hxA
  change x ∈ A m ∩ G ∪ ∅ \ G at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, -⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hG h2)
    exact hm j ((hau _ hj).trans (hau _ h1).symm)
  · exact h1

theorem isPartition_comp_of_null {B : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsPartition B) (σ : Fin 3 ↪ Fin k) (h0 : ∀ m, (∀ j, σ j ≠ m) → γ (B m) = 0) :
    IsPartition fun j ↦ B (σ j) := by
  refine ⟨fun j ↦ hB.1 (σ j), ?_⟩
  have hnull : ∀ᵐ x ∂γ, ∀ m, (∀ j, σ j ≠ m) → x ∉ B m := by
    rw [ae_all_iff]
    intro m
    by_cases hm : ∀ j, σ j ≠ m
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h0 m hm)] with x hx _
      exact hx
    · exact ae_of_all _ fun x h ↦ absurd h hm
  filter_upwards [hB.2, hnull] with x hxB hx
  obtain ⟨a, ha, hau⟩ := hxB
  have hj : ∃ j, σ j = a := by
    by_contra h
    push Not at h
    exact hx a h ha
  obtain ⟨j, rfl⟩ := hj
  exact ⟨j, ha, fun j' hj' ↦ σ.injective (hau _ hj')⟩

theorem sum_norm_sq_eq_of_null (σ : Fin 3 ↪ Fin k) {z : Fin k → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ m, (∀ j, σ j ≠ m) → z m = 0) :
    ∑ m ∈ (Finset.univ.map σ)ᶜ, ‖z m‖ ^ 2 = 0 :=
  Finset.sum_eq_zero fun m hm ↦ by
    rw [hz m fun j hj ↦ (Finset.mem_compl.1 hm) (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩),
      norm_zero]
    norm_num

theorem exists_propeller_near_of_null (hn : 2 ≤ n) {B : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsPartition B) (σ : Fin 3 ↪ Fin k) (h0 : ∀ m, (∀ j, σ j ≠ m) → γ (B m) = 0) :
    ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ∑ m, ‖moment (B m) - moment (propeller u v σ m)‖ ^ 2 ≤
        2 ^ 25 * (9 / (8 * π) - ∑ m, ‖moment (B m)‖ ^ 2) := by
  have hM := isPartition_comp_of_null hB σ h0
  have hs := sum_moment hM
  rw [Fin.sum_univ_three] at hs
  have hb2 : moment (B (σ 2)) = -moment (B (σ 0)) - moment (B (σ 1)) := by
    rw [← sub_eq_zero, ← hs]
    abel
  have hper := sum_norm_moment_sq_le_perimeter hM
  rw [Fin.sum_univ_three] at hper
  beta_reduce at hper
  rw [hb2] at hper
  obtain ⟨u, v, hu, hv, huv, hnear⟩ := exists_propeller_near_triangle hn hper
  refine ⟨u, v, hu, hv, huv, ?_⟩
  have hz : ∀ m, (∀ j, σ j ≠ m) → moment (B m) = 0 := fun m hm ↦ moment_eq_zero_of_null (h0 m hm)
  rw [sum_norm_sub_moment_propeller hu hv huv σ, sum_norm_sq_eq_of_null σ hz, add_zero,
    Fin.sum_univ_three]
  have hsplit := Finset.sum_add_sum_compl (Finset.univ.map σ) (fun m ↦ ‖moment (B m)‖ ^ 2)
  rw [sum_norm_sq_eq_of_null σ hz, add_zero, Finset.sum_map, Fin.sum_univ_three] at hsplit
  rw [← hsplit]
  rw [hb2]
  exact hnear

end B0172
