module

public import B0203.Blocks
public import B0177.Profile.Regular

@[expose] public noncomputable section

namespace B0203

open B0177 B0177.RankProfile B0179 B0179.RankProfile RingExpr TermSystem

universe u

theorem isRegular_self {U : Type u} [Ring U] (hU : IsVonNeumannRegular U) (s : SylvesterRank U) :
    s.IsRegular :=
  ⟨U, inferInstance, s, RingHom.id U, hU, fun A => by rw [RingHom.coe_id, Matrix.map_id]⟩

theorem termRankForm_bound {U : Type u} [Ring U] {s : SylvesterRank U} {m : ℕ}
    {e : Fin circuit.size → RM U m m} {p : Matrix (Fin m) (Fin m) U}
    {v : Fin 4 → Matrix (Fin m) (Fin m) U}
    (hread : ∀ t ∈ support Term.equations, |evaluate (circuit.rankForm (name Term.equations t))
      (profile s (n := fun _ => m) e) - s.rankOn (cornerEval p v t)| ≤
        (cost t + 1) * (1000 * circuit.defectValue s e))
    {t : RingExpr (Fin 4)} (ht : t ∈ support Term.equations) {M : RM U m m}
    (hM : cornerEval p v t = M) :
    |evaluate (termRankForm t) (profile s (n := fun _ => m) e) - s.rank M| ≤
      (cost t + 1) * (1000 * evaluate circuit.defect (profile s (n := fun _ => m) e)) := by
  have h := hread t ht
  rwa [hM, s.rankOn_fin] at h

theorem regularityForm_nonneg_of_isRegular {R : Type u} [Ring R] {r : SylvesterRank R}
    (hr : r.IsRegular) {K : ℤ} (hK : 36000 ≤ K) {m : ℕ} {n : Fin circuit.size → ℕ}
    (A : ∀ i, RM R m (n i)) : 0 ≤ evaluate (regularityForm K) (profile r A) := by
  obtain ⟨U, _, s, m', e, hU, -, he, hh⟩ := mem_regularProfiles A hr
  rw [hh]
  obtain ⟨p, v, -, hpv, -, hread⟩ := exists_decoding Term.equations s hU e he
  have hD : 0 ≤ evaluate circuit.defect (profile s (n := fun _ => m') e) :=
    Circuit.defect_nonneg (matrixRankPolymatroid U s _ m' (fun _ => m') e)
  have hT := ((matrixInequality.1 U s).1.mp (isRegular_self hU s)) m' (v 0) (v 1) (v 2)
  have hZ := rank_add_mul_le_concatCols s (v 1 * v 0) (v 2 * v 0) (v 3)
  have b₁ := termRankForm_bound hread mem_x (M := v 0) rfl
  have b₂ := termRankForm_bound hread mem_square (M := v 0 * v 0) rfl
  have b₃ := termRankForm_bound hread mem_twistedCommutator_one
    (cornerEval_twistedCommutator v p 1 (hpv 1).1)
  have b₄ := termRankForm_bound hread mem_twistedCommutator_two
    (cornerEval_twistedCommutator v p 2 (hpv 2).1)
  have b₅ := termRankForm_bound hread mem_combination (M := v 1 * v 0 + v 2 * v 0 * v 3) rfl
  rw [cost_x] at b₁
  rw [cost_square] at b₂
  rw [cost_twistedCommutator] at b₃ b₄
  rw [cost_combination] at b₅
  rw [pow_two] at hT
  rw [evaluate_regularityForm]
  rw [abs_le] at b₁ b₂ b₃ b₄ b₅
  norm_num at b₁ b₂ b₃ b₄ b₅
  have hK' : (36000 : ℝ) ≤ K := by exact_mod_cast hK
  linarith [b₁.1, b₂.1, b₃.1, b₄.1, b₅.2, mul_le_mul_of_nonneg_right hK' hD]

end B0203
