module

public import B0189.Haemers.Compression
public import B0189.Haemers.Product

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

theorem fractionalHaemersBound_le_strongProduct (K : Type) [Field K] (G H : Graph) :
    fractionalHaemersBound K G * fractionalHaemersBound K H ≤
      fractionalHaemersBound K (strongProduct G H) := by
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · rw [fractionalHaemersBound_empty K hG, zero_mul]
    exact fractionalHaemersBound_nonneg _ _
  rcases Nat.eq_zero_or_pos H.n with hH | hH
  · rw [fractionalHaemersBound_empty K hH, mul_zero]
    exact fractionalHaemersBound_nonneg _ _
  have : Nonempty (Fin G.n) := ⟨⟨0, hG⟩⟩
  refine le_csInf (fractionalHaemersValues_nonempty K (strongProduct G H)) ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  let e : Fin G.n × Fin H.n ≃ Fin (strongProduct G H).n :=
    Fintype.equivFin (Fin G.n × Fin H.n)
  have he : ∀ v w i j, (strongProduct G H).rel (e (v, i)) (e (w, j)) ↔
      G.rel v w ∧ H.rel i j := by
    intro v w i j
    change (G.rel (e.symm (e (v, i))).1 (e.symm (e (w, j))).1 ∧
      H.rel (e.symm (e (v, i))).2 (e.symm (e (w, j))).2) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  let f := fun (v : Fin G.n) (a : Fin H.n × Fin t) => (e (v, a.1), a.2)
  let N := fun v => M.submatrix (f v) (f v)
  have hN : ∀ v, IsFittingMatrix H t (N v) := by
    intro v
    exact ⟨fun i a b => hM.1 _ a b, fun i j hij a b =>
      hM.2 _ _ (fun h => hij ((he v v i j).1 h).2) a b⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min (fun v => (N v).rank)
  let s := (N v₀).rank
  have hs : 0 < s := rank_pos_of_fit hH ht (hN v₀)
  choose L R hLR using fun v => exists_mul_mul_eq_one_of_le_rank (N v) (hv₀ v)
  obtain ⟨X, Y, hXY⟩ := exists_mul_eq_rank M
  let A := fun v => X.submatrix (f v) id
  let B := fun v => Y.submatrix id (f v)
  have hab : ∀ v w, A v * B w = M.submatrix (f v) (f w) := by
    intro v w
    change (X * Y).submatrix (f v) (f w) = _
    rw [hXY]
  have hzero : ∀ v w, ¬ G.rel v w → A v * B w = 0 := by
    intro v w hvw
    rw [hab]
    ext ⟨i, a⟩ ⟨j, b⟩
    exact hM.2 _ _ (fun h => hvw ((he v w i j).1 h).1) a b
  have hg : fractionalHaemersBound K G ≤ (M.rank : ℝ) / s := by
    refine fractionalHaemersBound_le_of_factorization hs (fun v => L v * A v)
      (fun w => B w * R w) (fun v => ?_) (fun v w hvw => ?_)
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (L v), hab]
      exact hLR v
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (L v), hzero v w hvw, Matrix.mul_zero,
        Matrix.zero_mul]
  have hh : fractionalHaemersBound K H ≤ (s : ℝ) / t :=
    fractionalHaemersBound_le ht (hN v₀)
  exact (mul_le_mul hg hh (fractionalHaemersBound_nonneg _ _) (by positivity)).trans_eq
    (div_mul_div_cancel₀ (by positivity : (s : ℝ) ≠ 0))

theorem fractionalHaemersBound_strongProduct (K : Type) [Field K] (G H : Graph) :
    fractionalHaemersBound K (strongProduct G H) =
      fractionalHaemersBound K G * fractionalHaemersBound K H :=
  le_antisymm (fractionalHaemersBound_strongProduct_le K G H)
    (fractionalHaemersBound_le_strongProduct K G H)

end B0189

end
