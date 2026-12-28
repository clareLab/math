module

public import B0174.Abelian.PolynomialRing
public import B0174.Algebra.HighDim
public import B0174.Cocycle.Main
public import B0174.Integer.Sharp

public section

namespace B0174

open Matrix Statements

universe u

theorem graphHeightThreshold : GraphHeightThreshold.{u} := by
  refine ⟨lowHeightRepair, ?_⟩
  intro r hr τ hτ δ hδ L
  obtain ⟨n, C, hn, hu, hc, hh, hf⟩ := heightThresholdSharp τ hτ δ hδ L
  let j : Fin 3 → Fin r := Fin.castLE hr
  let q : Fin r → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have hq (i : Fin 3) : q (j i) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨n, fun i => C (q i), hn, fun i => hu (q i),
    fun i k => hc (q i) (q k), fun i => hh (q i), ?_⟩
  intro F _ _ m A hA
  let B : Fin 3 → Matrix (Fin m) (Fin m) F := fun i => A (j i)
  have hB (i k : Fin 3) : B i * B k = B k * B i := hA _ _
  let M := max n m
  have hnM : n ≤ M := le_max_left _ _
  have hmM : m ≤ M := le_max_right _ _
  have hcomm : ∀ i j, pad M (B i) * pad M (B j) = pad M (B j) * pad M (B i) := by
    intro i j
    rw [← pad_mul hmM, ← pad_mul hmM, hB]
  obtain ⟨D, hD, hdist⟩ := exists_complex_commuting
    (fun i => pad M ((C i).map (Int.castRingHom ℚ))) (fun i => pad M (B i)) Set.univ
    (fun x _ => hcomm x.1 x.2)
  obtain ⟨i, hi⟩ := hf M D fun i j => hD (i, j) (Set.mem_univ _)
  rw [padDist_eq_of_le hnM] at hi
  have h : ((pad M ((C i).map (Int.castRingHom ℚ))).map (algebraMap ℚ ℂ) - D i).rank ≤
      ((pad M ((C i).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) - pad M (B i)).rank :=
    hdist i
  rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map] at h
  refine ⟨j i, ?_⟩
  show _ ≤ ((pad M ((C (q (j i))).map (Int.castRingHom F)) - pad M (B i)).rank : ℝ)
  rw [hq]
  exact hi.trans (Nat.cast_le.mpr h)

theorem commutativeAlgebraRankObstruction : CommutativeAlgebraRankObstruction.{u} := by
  refine ⟨polynomialRingNotRankStable, fun R _ _ _ hR => ?_⟩
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [ringKrullDim_eq_bot_iff_subsingleton.mpr h] at hR
    simp at hR
  exact highDimNotRankStable R hR

theorem monomialRankStability : MonomialRankStability := by
  intro r hr ε hε
  obtain ⟨e, he, hrep⟩ := near_monomial_repair r hr ε hε
  refine ⟨e / 1562, by positivity, ?_⟩
  intro F _ n C hc hm
  have hle : e / 1562 * n ≤ e * n :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine hrep F n C (fun i j => (hc i j).trans hle) ?_
  intro i
  rcases hm i with ⟨M, hM, h⟩ | ⟨hrk, hcount⟩
  · exact ⟨M, hM, h.trans hle⟩
  · obtain ⟨M, hM, h⟩ := (B0034.R0077 F n (C i)).2.1
    refine ⟨M, hM, h.trans ?_⟩
    linarith

end B0174
