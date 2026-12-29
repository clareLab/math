module

public import B0183.ProP.MatrixRepresentation

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.MatrixRepresentation

open Matrix Series

universe u v w z l

variable {S : Type u} [Ring S] {T : Type v} [Ring T] (ρ : S →+* T)
  (hρ : Function.Surjective ρ) (s : S) (hs : ∀ a, ρ a = 0 → s ∣ a)
  {a c : ℕ}

include hρ hs in
theorem lift_factorization (F : Mat S a c) :
    ∃ (r : ℕ) (D : Mat S a c) (P : Mat S a r) (Q : Mat S r c),
      innerRank (F.map ρ) = r ∧ ∀ i j, F i j = s * D i j + (P * Q) i j := by
  obtain ⟨A, B, hAB⟩ := Nat.sInf_mem
    (show {r : ℕ | ∃ (P : Mat T a r) (Q : Mat T r c), F.map ρ = P * Q}.Nonempty from
      ⟨c, F.map ρ, 1, (Matrix.mul_one _).symm⟩)
  choose p hp using fun i j => hρ (A i j)
  choose q hq using fun i j => hρ (B i j)
  let P := Matrix.of p
  let Q := Matrix.of q
  have he : F.map ρ = (P * Q).map ρ := by
    rw [Matrix.map_mul, show P.map ρ = A from Matrix.ext hp,
      show Q.map ρ = B from Matrix.ext hq]
    exact hAB
  have hd : ∀ i j, s ∣ F i j - (P * Q) i j := by
    intro i j
    apply hs
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun (congrFun he i) j)
  choose d hd using hd
  exact ⟨innerRank (F.map ρ), Matrix.of d, P, Q, rfl, fun i j => sub_eq_iff_eq_add.mp (hd i j)⟩

variable {R : Type w} [CommRing R] [IsDomain R]
  {ι : Type z} [Fintype ι] [DecidableEq ι]

include hρ hs in
theorem exists_rank_lift (φ : S →+* Matrix ι ι R) {t : R}
    (he : φ s = t • 1) (ht : t ≠ 0) (h k : ℕ) (F : Mat S a c)
    {α : Type z} [Fintype α] [DecidableEq α] (i : α → Fin a × ι) (j : α → Fin c × ι)
    (hc : k * Fintype.card ι < Fintype.card α)
    (hd : ¬ t ^ h ∣ ((evaluate φ F).submatrix i j).det) :
    ∃ (d : ℕ) (B : Mat S (a + d) (c + d)), k + d < innerRank (B.map ρ) ∧
      ∀ {L : Type w} [Field L] {β : Type l} [Fintype β] [DecidableEq β]
        (ψ : S →+* Matrix β β L) (u : L), ψ s = u • 1 → u ≠ 0 →
          (evaluate ψ B).rank ≤ (evaluate ψ F).rank + d * Fintype.card β := by
  induction h generalizing a c k α with
  | zero => exact (hd (by rw [pow_zero]; exact one_dvd _)).elim
  | succ h ih =>
    by_cases hr : k < innerRank (F.map ρ)
    · exact ⟨0, F, hr, fun ψ u _ _ => by simp⟩
    obtain ⟨r, D, P, Q, hr', hF⟩ := lift_factorization ρ hρ s hs F
    have hc' : r * Fintype.card ι < Fintype.card α :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hc
    let i' := borderEquiv a r ι ∘ Sum.map i (id : Fin r × ι → Fin r × ι)
    let j' := borderEquiv c r ι ∘ Sum.map j (id : Fin r × ι → Fin r × ι)
    let M := border s D P Q
    have hd' : ¬ t ^ h ∣ ((evaluate φ M).submatrix i' j').det := by
      intro hx
      apply hd
      rw [pow_succ']
      exact (mul_dvd_mul_left t hx).trans (det_border φ he D P Q ht hF i j hc')
    have hcard : (k + r) * Fintype.card ι < Fintype.card (α ⊕ Fin r × ι) := by
      rw [add_mul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact Nat.add_lt_add_right hc _
    obtain ⟨d, B, hb, hB⟩ := ih (k + r) M i' j' hcard hd'
    refine ⟨r + d, ?_⟩
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    refine ⟨B, hb, fun ψ u hψ hu => ?_⟩
    rw [add_mul, ← Nat.add_assoc]
    exact (hB ψ u hψ hu).trans (Nat.add_le_add_right
      (rank_border D P Q ψ hψ hu hF) _)

end B0183.MatrixRepresentation
