module

public import B0034.Statements.Main

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements

variable {n : ℕ}

section Ring

variable {R : Type*} [CommRing R]

theorem minor_eq_det (A : Matrix (Fin n) (Fin n) R) {I J : Finset (Fin n)} {k : ℕ}
    (hI : I.card = k) (hJ : J.card = k) :
    minor A I J = (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
  subst hI
  rw [minor, dite_eq_left hJ]

theorem minor_empty (A : Matrix (Fin n) (Fin n) R) : minor A ∅ ∅ = 1 := by
  rw [minor_eq_det A Finset.card_empty Finset.card_empty]
  exact Matrix.det_isEmpty

theorem minor_eq_zero_of_card_ne (A : Matrix (Fin n) (Fin n) R) {I J : Finset (Fin n)}
    (h : J.card ≠ I.card) : minor A I J = 0 := by
  rw [minor, dite_eq_right h]

theorem submatrix_orderEmbOfFin {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (I J : Finset (Fin n)) {k : ℕ} (hI : I.card = k) (hJ : J.card = k) :
    A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) =
      (A.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).submatrix
        (I.orderIsoOfFin hI).toEquiv (J.orderIsoOfFin hJ).toEquiv := by
  ext a b
  rfl

theorem minor_submatrix_orderEmb (A : Matrix (Fin n) (Fin n) R) {k : ℕ}
    (e₁ e₂ : Fin k ↪o Fin n) (I J : Finset (Fin k)) :
    minor (A.submatrix e₁ e₂) I J = minor A (I.map e₁.toEmbedding) (J.map e₂.toEmbedding) := by
  by_cases hc : J.card = I.card
  · have h1 : (I.map e₁.toEmbedding).card = I.card := Finset.card_map _
    have h2 : (J.map e₂.toEmbedding).card = I.card := (Finset.card_map _).trans hc
    rw [minor_eq_det _ rfl hc, minor_eq_det A h1 h2, Matrix.submatrix_submatrix]
    congr 2
    · exact Finset.orderEmbOfFin_unique h1
        (fun x => Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
        (e₁.strictMono.comp (I.orderEmbOfFin rfl).strictMono)
    · exact Finset.orderEmbOfFin_unique h2
        (fun x => Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
        (e₂.strictMono.comp (J.orderEmbOfFin hc).strictMono)
  · rw [minor_eq_zero_of_card_ne _ hc, minor_eq_zero_of_card_ne]
    simpa using hc

end Ring

section Field

variable {K : Type*} [Field K]

theorem det_ne_zero_iff_rank_eq {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m K) :
    M.det ≠ 0 ↔ M.rank = Fintype.card m := by
  constructor
  · exact fun h => Matrix.rank_of_det_ne_zero h
  · intro h
    have h1 : Function.Surjective M.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr h
    have h2 : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp h1
    exact ((Matrix.isUnit_iff_isUnit_det M).mp h2).ne_zero

theorem rank_submatrix_orderEmbOfFin (A : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n))
    {k : ℕ} (hI : I.card = k) (hJ : J.card = k) :
    (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).rank =
      (A.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).rank := by
  rw [submatrix_orderEmbOfFin A I J hI hJ, Matrix.rank_submatrix]

theorem minor_ne_zero_iff (A : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    minor A I J ≠ 0 ↔ I.card = J.card ∧
      (A.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).rank = I.card := by
  by_cases hc : J.card = I.card
  · rw [minor_eq_det A rfl hc, det_ne_zero_iff_rank_eq, rank_submatrix_orderEmbOfFin,
      Fintype.card_fin]
    exact ⟨fun h => ⟨hc.symm, h⟩, fun h => h.2⟩
  · rw [minor_eq_zero_of_card_ne A hc]
    simp only [ne_eq, not_true_eq_false, false_iff, not_and]
    exact fun h => absurd h.symm hc

theorem minor_map {L : Type*} [Field L] (σ : K →+* L) (A : Matrix (Fin n) (Fin n) K)
    (I J : Finset (Fin n)) : minor (A.map σ) I J = σ (minor A I J) := by
  by_cases hc : J.card = I.card
  · rw [minor_eq_det _ rfl hc, minor_eq_det _ rfl hc, RingHom.map_det, RingHom.mapMatrix_apply,
      Matrix.submatrix_map]
  · rw [minor_eq_zero_of_card_ne _ hc, minor_eq_zero_of_card_ne _ hc, map_zero]

theorem one_le_minorCount (A : Matrix (Fin n) (Fin n) K) : 1 ≤ minorCount A := by
  have : Nonempty {p : Finset (Fin n) × Finset (Fin n) // minor A p.1 p.2 ≠ 0} :=
    ⟨⟨(∅, ∅), by simp [minor_empty]⟩⟩
  exact Nat.card_pos

theorem minorCount_pos (A : Matrix (Fin n) (Fin n) K) : (0 : ℝ) < minorCount A := by
  exact_mod_cast one_le_minorCount A

theorem minorCount_submatrix_le (A : Matrix (Fin n) (Fin n) K) {k : ℕ}
    (e₁ e₂ : Fin k ↪o Fin n) : minorCount (A.submatrix e₁ e₂) ≤ minorCount A := by
  let f : {p : Finset (Fin k) × Finset (Fin k) // minor (A.submatrix e₁ e₂) p.1 p.2 ≠ 0} →
      {p : Finset (Fin n) × Finset (Fin n) // minor A p.1 p.2 ≠ 0} :=
    fun p => ⟨(p.1.1.map e₁.toEmbedding, p.1.2.map e₂.toEmbedding), by
      rw [← minor_submatrix_orderEmb A e₁ e₂]
      exact p.2⟩
  refine Nat.card_le_card_of_injective f ?_
  rintro ⟨⟨I, J⟩, hp⟩ ⟨⟨I', J'⟩, hp'⟩ h
  simp only [f, Subtype.mk.injEq, Prod.mk.injEq, Finset.map_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

end Field

end B0034
