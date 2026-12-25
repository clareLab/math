module

public import B0120.Characters

@[expose] public section

namespace B0120

open Module

theorem sum_finrank_map_inf_comm {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : Representation K G V)
    (A B : Submodule K V) :
    ∑ t, finrank K ↥(A.map (ρ t) ⊓ B) = ∑ t, finrank K ↥(B.map (ρ t) ⊓ A) := by
  rw [← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun t _ => ?_
  show finrank K ↥(A.map (ρ t⁻¹) ⊓ B) = finrank K ↥(B.map (ρ t) ⊓ A)
  have e : A.map (ρ t⁻¹) ⊓ B = (A ⊓ B.map (ρ t)).map (ρ t⁻¹) := by
    rw [map_representation_inf, ← map_representation_mul, inv_mul_cancel, map_one,
      Module.End.one_eq_id, Submodule.map_id]
  rw [e, finrank_map_representation, inf_comm]

theorem sq_add_le_mul {a b x y u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (h1 : c * u ^ 2 ≤ a * x) (h2 : c * v ^ 2 ≤ b * y) :
    c * (u + v) ^ 2 ≤ (a + b) * (x + y) := by
  have h3 : (c * u ^ 2) * (c * v ^ 2) ≤ (a * x) * (b * y) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (2 * c * u * v) ^ 2 ≤ (a * y + b * x) ^ 2 := by
    nlinarith [sq_nonneg (a * y - b * x)]
  have h5 : 2 * c * u * v ≤ a * y + b * x :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4
  nlinarith

section Bounds

variable {K X Y G ι : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [Group G] [Fintype G] [Fintype ι]
  [DecidableEq ι] (χ : ι → G →* Kˣ) (hχ : Function.Injective χ) (M : ι → X →ₗ[K] Y)

omit [FiniteDimensional K Y] [DecidableEq ι] in
theorem sum_finrank_range_eq :
    (∑ t, (finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i)) : ℝ)) =
      Fintype.card G * finrank K ↥(LinearMap.range (productMap M)) -
        ∑ t, (finrank K ↥((LinearMap.range (productMap M)).map (diagonalRepresentation χ M t) ⊓
          LinearMap.ker (sumMap M)) : ℝ) := by
  have h : ∀ t, (finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i)) : ℝ) =
      finrank K ↥(LinearMap.range (productMap M)) -
        finrank K ↥((LinearMap.range (productMap M)).map (diagonalRepresentation χ M t) ⊓
          LinearMap.ker (sumMap M)) := fun t => by
    rw [finrank_range_combination]
    have h1 := Submodule.finrank_mono (inf_le_left :
      (LinearMap.range (productMap M)).map (diagonalRepresentation χ M t) ⊓
        LinearMap.ker (sumMap M) ≤ (LinearMap.range (productMap M)).map
          (diagonalRepresentation χ M t))
    rw [finrank_map_representation] at h1
    push_cast [h1]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [FiniteDimensional K Y] in
theorem ncRank_le_finrank_range (hχ : Function.Injective χ) :
    ncRank M ≤ finrank K ↥(LinearMap.range (productMap M)) := by
  have h := invariant_bound χ M hχ ⊥ (fun t => by simp)
  have e1 : finrank K ↥(LinearMap.range (productMap M) ⊓ ⊥) = 0 := by
    rw [inf_bot_eq, finrank_bot]
  have e2 : finrank K ↥(LinearMap.ker (sumMap M) ⊓ ⊥) = 0 := by
    rw [inf_bot_eq, finrank_bot]
  rw [e1, e2, finrank_bot] at h
  have : (ncRank M : ℝ) ≤ finrank K ↥(LinearMap.range (productMap M)) := by
    push_cast at h; linarith
  exact_mod_cast this

omit [FiniteDimensional K Y] in
include hχ in
theorem character_bound_of_ncRank_eq (hν : ncRank M = finrank K X) :
    (Fintype.card G : ℝ) * (ncRank M : ℝ) ^ 2 ≤
      (∑ i, (finrank K ↥(LinearMap.range (M i)) : ℝ)) *
        ∑ t, (finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i)) : ℝ) := by
  set K₀ := LinearMap.range (productMap M)
  set H₀ := LinearMap.ker (sumMap M)
  set D := diagonalRepresentation χ M
  have hk : ncRank M = finrank K K₀ :=
    le_antisymm (ncRank_le_finrank_range χ M hχ) (hν ▸ LinearMap.finrank_range_le _)
  have hB := orbitIntersectionBound K _ G D K₀ H₀ 0 (fun P hP => by
    have := invariant_bound χ M hχ P hP
    rw [hk] at this
    linarith)
  rw [finrank_blocks] at hB
  rw [sum_finrank_range_eq χ M, hk]
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set S : ℝ := ∑ i, (finrank K ↥(LinearMap.range (M i)) : ℝ)
  set c : ℝ := (Fintype.card G : ℝ)
  set k : ℝ := (finrank K K₀ : ℝ)
  set T : ℝ := ∑ t, (finrank K ↥(K₀.map (D t) ⊓ H₀) : ℝ)
  have hS : (∑ i, finrank K ↥(LinearMap.range (M i)) : ℕ) = S := by push_cast; rfl
  rw [hS] at hB
  rw [div_le_iff₀ hc] at hB
  have hkS : k ≤ S := by
    have := Submodule.finrank_le K₀
    rw [finrank_blocks] at this
    simp only [k, S]; exact_mod_cast this
  rcases (show (0 : ℝ) ≤ k from Nat.cast_nonneg _).lt_or_eq with hk0 | hk0
  · have hSpos : 0 < S := lt_of_lt_of_le hk0 hkS
    have e : S * (k ^ 2 / S) = k ^ 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hB hSpos.le
    nlinarith
  · have hT : T ≤ 0 := by rw [← hk0] at hB; simpa using hB
    have hT' : 0 ≤ T := Finset.sum_nonneg fun t _ => Nat.cast_nonneg _
    have hT0 : T = 0 := le_antisymm hT hT'
    rw [← hk0, hT0]
    simp

omit [FiniteDimensional K Y] [DecidableEq ι] in
theorem sum_finrank_inf_le_mul :
    (∑ t, (finrank K ↥((LinearMap.range (productMap M)).map (diagonalRepresentation χ M t) ⊓
        LinearMap.ker (sumMap M)) : ℝ)) ≤
      Fintype.card G * finrank K ↥(LinearMap.range (productMap M)) := by
  have h : ∀ t, (finrank K ↥((LinearMap.range (productMap M)).map (diagonalRepresentation χ M t) ⊓
      LinearMap.ker (sumMap M)) : ℝ) ≤ finrank K ↥(LinearMap.range (productMap M)) := fun t => by
    have := Submodule.finrank_mono (inf_le_left :
      (LinearMap.range (productMap M)).map (diagonalRepresentation χ M t) ⊓
        LinearMap.ker (sumMap M) ≤ (LinearMap.range (productMap M)).map
          (diagonalRepresentation χ M t))
    rw [finrank_map_representation] at this
    exact_mod_cast this
  calc _ ≤ ∑ _t : G, (finrank K ↥(LinearMap.range (productMap M)) : ℝ) :=
        Finset.sum_le_sum fun t _ => h t
    _ = _ := by simp

include hχ in
theorem character_bound_of_target (hν : ncRank M = finrank K Y) :
    (Fintype.card G : ℝ) * (ncRank M : ℝ) ^ 2 ≤
      (∑ i, (finrank K ↥(LinearMap.range (M i)) : ℝ)) *
        ∑ t, (finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i)) : ℝ) := by
  have hTk := sum_finrank_inf_le_mul χ M
  set K₀ := LinearMap.range (productMap M)
  set H₀ := LinearMap.ker (sumMap M)
  set D := diagonalRepresentation χ M
  have hk := ncRank_le_finrank_range χ M hχ
  have hrange : LinearMap.range (sumMap M) = ⊤ := by
    have h1 : (⨆ i, LinearMap.range (M i)) ≤ LinearMap.range (sumMap M) := iSup_le fun i => by
      rintro _ ⟨x, rfl⟩
      exact ⟨Pi.single i ((M i).rangeRestrict x), by rw [sumMap_single]; rfl⟩
    have h2 : (⨆ i, LinearMap.range (M i)) = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (hν ▸ ncRank_le_finrank_iSup M))
    exact top_le_iff.1 (h2 ▸ h1)
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumMap M)
  rw [hrange, finrank_top, finrank_blocks] at hrn
  have hrn' : (finrank K Y : ℝ) + finrank K H₀ =
      ∑ i, (finrank K ↥(LinearMap.range (M i)) : ℝ) := by exact_mod_cast hrn
  have hB := orbitIntersectionBound K _ G D H₀ K₀ ((finrank K K₀ : ℝ) - ncRank M)
    (fun P hP => by
      have := invariant_bound χ M hχ P hP
      linarith)
  rw [finrank_blocks] at hB
  have hcomm : (∑ t, (finrank K ↥(H₀.map (D t) ⊓ K₀) : ℝ)) =
      ∑ t, (finrank K ↥(K₀.map (D t) ⊓ H₀) : ℝ) := by
    exact_mod_cast (sum_finrank_map_inf_comm D K₀ H₀).symm
  rw [hcomm] at hB
  rw [sum_finrank_range_eq χ M]
  have hνk : (ncRank M : ℝ) ≤ finrank K K₀ := by exact_mod_cast hk
  have hνY : (ncRank M : ℝ) = finrank K Y := by rw [hν]
  have hkS : (finrank K K₀ : ℝ) ≤ ∑ i, (finrank K ↥(LinearMap.range (M i)) : ℝ) := by
    have := Submodule.finrank_le K₀
    rw [finrank_blocks] at this
    exact_mod_cast this
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set S : ℝ := ∑ i, (finrank K ↥(LinearMap.range (M i)) : ℝ)
  set c : ℝ := (Fintype.card G : ℝ)
  set k : ℝ := (finrank K K₀ : ℝ)
  set T : ℝ := ∑ t, (finrank K ↥(K₀.map (D t) ⊓ H₀) : ℝ)
  set ν : ℝ := (ncRank M : ℝ)
  set h : ℝ := (finrank K H₀ : ℝ)
  have hS : ((∑ i, finrank K ↥(LinearMap.range (M i)) : ℕ) : ℝ) = S := by push_cast; rfl
  rw [hS] at hB
  have hhS : h = S - ν := by linarith
  rw [div_le_iff₀ hc] at hB
  rcases (show (0 : ℝ) ≤ ν from Nat.cast_nonneg _).lt_or_eq with hν0 | hν0
  · have hSpos : 0 < S := by linarith
    have e : S * (h ^ 2 / S) = h ^ 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hB hSpos.le
    rw [hhS] at e h2
    nlinarith
  · rw [← hν0]
    have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hkS
    have : 0 ≤ c * k - T := by linarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg hS0 this

include hχ in
theorem character_bound :
    (Fintype.card G : ℝ) * (ncRank M : ℝ) ^ 2 ≤
      (∑ i, (finrank K ↥(LinearMap.range (M i)) : ℝ)) *
        ∑ t, (finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i)) : ℝ) := by
  obtain ⟨U, hU⟩ := exists_ncRank_eq M
  have hα := character_bound_of_target χ hχ (fun i => (M i).restrict (mem_iSup_map M U i))
    (ncRank_restrict M U hU)
  have hγ := character_bound_of_ncRank_eq χ hχ
    (fun i => U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i)) (ncRank_mapQ M U hU)
  rw [ncRank_restrict M U hU] at hα
  rw [ncRank_mapQ M U hU] at hγ
  have hν : (ncRank M : ℝ) = finrank K ↥(⨆ i, U.map (M i)) + finrank K (X ⧸ U) := by
    have h1 := Submodule.finrank_quotient_add_finrank U
    have h2 : ncRank M = finrank K ↥(⨆ i, U.map (M i)) + finrank K (X ⧸ U) := by omega
    exact_mod_cast h2
  have hS : ∀ i, (finrank K ↥(LinearMap.range ((M i).restrict (mem_iSup_map M U i))) : ℝ) +
      finrank K ↥(LinearMap.range (U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i))) ≤
        finrank K ↥(LinearMap.range (M i)) := fun i => by
    exact_mod_cast finrank_range_restrict_add_mapQ_le (M i) U _ (mem_iSup_map M U i)
  have hT : ∀ t, (finrank K ↥(LinearMap.range
      (∑ i, ((χ i t : Kˣ) : K) • (M i).restrict (mem_iSup_map M U i))) : ℝ) +
      finrank K ↥(LinearMap.range
        (∑ i, ((χ i t : Kˣ) : K) • U.mapQ (⨆ j, U.map (M j)) (M i) (mem_iSup_map M U i))) ≤
        finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i)) := fun t => by
    exact_mod_cast finrank_range_sum_le M U (fun i => ((χ i t : Kˣ) : K))
  have hS' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hS i
  have hT' := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hT t
  rw [Finset.sum_add_distrib] at hS' hT'
  rw [hν]
  refine (sq_add_le_mul (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hα hγ).trans ?_
  exact mul_le_mul hS' hT' (add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

end Bounds

theorem rankUncertaintyCharactersBound : Statements.RankUncertaintyCharactersBound := by
  intro K X Y G ι _ _ _ _ _ _ _ _ _ _ χ hχ M
  classical
  have h := character_bound χ hχ M
  exact_mod_cast h

end B0120
